
/- The C extractor appends this file inside AsyncC after the generated
   expressions. The counter is UInt32, while the clock and its products are
   UInt64. C promotes the bounded unsigned frame count before multiplying. -/

def clock (r s m : Nat) := cTick (.ofNat r) (.ofNat s) (.ofNat m)
def needed (r s m : Nat) := cNeed (.ofNat r) (.ofNat s) (.ofNat m)

theorem tile {r s m : Nat} (hr : r < unit) (lo : unit ≤ s)
    (hi : s ≤ upper) (hm : m ≤ 4096) :
    (cTake (clock r s m)).toNat = consumed r s m ∧
    (cPhase (clock r s m)).toNat = residue r s m := by
  have clockOk : (clock r s m).toNat = tick r s m := by
    unfold clock cTick
    rw [UInt64.mul_comm]
    exact u64_tick hr lo hi hm
  have size := (pull_bounds hr lo hi hm).2.1
  have cast : consumed r s m < 2 ^ 32 := by omega
  unfold cTake cPhase
  rw [UInt64.toNat_toUInt32, UInt64.toNat_div, UInt64.toNat_mod, clockOk]
  exact ⟨Nat.mod_eq_of_lt cast, rfl⟩

theorem admission {r s m : Nat} (hr : r < unit) (lo : unit ≤ s)
    (hi : s ≤ upper) (hm : m ≤ 4096) (available : UInt32) :
    (needed r s m).toNat = consumed r s m ∧
    (¬cReject (needed r s m) available ↔ consumed r s m ≤ available.toNat) := by
  have count : (needed r s m).toNat = consumed r s m := by
    have expected := (tile hr lo hi hm).1
    unfold cTake clock cTick at expected
    unfold needed cNeed
    rw [expected]
  refine ⟨count, ?_⟩
  change ¬(available < needed r s m) ↔ _
  rw [UInt32.lt_iff_toNat_lt, count, Nat.not_lt]

/-- Each tile must fit in the remaining snapshot. Accumulate read releases
    modulo 2^32 and carry the actual fractional remainder to the next tile. -/
def renders (s : Nat) : List Nat → Nat → Nat → UInt32 → UInt32 → Nat → Prop
  | [], r, _, x, y, last => x = y ∧ r = last
  | m :: rest, r, avail, x, y, last =>
    let t := clock r s m
    let n := cTake t
    n.toNat ≤ avail ∧
      renders s rest (cPhase t).toNat (avail-n.toNat) (cRead x n) y last

theorem render {r s avail : Nat} (hr : r < unit) (lo : unit ≤ s) (hi : s ≤ upper)
    (parts : List Nat) (hm : parts.sum ≤ 4096)
    (ok : consumed r s parts.sum ≤ avail) (x : UInt32) :
    renders s parts r avail x (x + .ofNat (consumed r s parts.sum)) (residue r s parts.sum) := by
  induction parts generalizing r avail x with
  | nil =>
    have h0 : consumed r s 0 = 0 := by
      simpa only [consumed, tick, Nat.zero_mul, Nat.add_zero] using Nat.div_eq_of_lt hr
    have h1 : residue r s 0 = r := by
      simpa only [residue, tick, Nat.zero_mul, Nat.add_zero] using Nat.mod_eq_of_lt hr
    simp [renders, h0, h1]
  | cons m rest ih =>
    rw [List.sum_cons] at hm ok ⊢
    have t := tile hr lo hi (show m ≤ 4096 by omega)
    have d := split r s m rest.sum
    rw [d.1] at ok
    rw [d.1, d.2, renders]
    dsimp only
    rw [t.1, t.2]
    refine ⟨by omega, ?_⟩
    have step := ih (division r s m).2 (show rest.sum ≤ 4096 by omega)
      (avail := avail-consumed r s m) (by omega) (cRead x (cTake (clock r s m)))
    have cast : UInt32.ofNat (consumed r s m) = cTake (clock r s m) := by
      rw [← t.1, UInt32.ofNat_toNat]
    rw [UInt32.ofNat_add, cast, ← UInt32.add_assoc]
    exact step

theorem pull {r s : Nat} (hr : r < unit) (lo : unit ≤ s) (hi : s ≤ upper)
    (parts : List Nat) (hm : parts.sum ≤ 4096) (available x : UInt32)
    (ok : ¬cReject (needed r s parts.sum) available) :
    renders s parts r available.toNat x (x + needed r s parts.sum) (residue r s parts.sum) := by
  obtain ⟨count, guard⟩ := admission hr lo hi hm available
  have result := render hr lo hi parts hm (guard.mp ok) x
  rw [← count, UInt32.ofNat_toNat] at result
  exact result

/-- The packet may exactly fill the available space. The total cursors
    can span any number of UInt32 wraps, provided the observed gap is valid. -/
theorem push_admission {w r cap packet : Nat}
    (hr : r ≤ w) (hc : cap ≤ 1048576) (hw : w-r ≤ cap) (hp : packet ≤ cap) :
    (¬ cOverflow (.ofNat packet) (.ofNat cap) (.ofNat w) (.ofNat r) ↔
      w-r+packet ≤ cap) := by
  have used := u32_distance hr (by unfold scale; omega)
  have capacity : (UInt32.ofNat cap).toNat = cap := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have valid : UInt32.ofNat w - UInt32.ofNat r ≤ UInt32.ofNat cap := by
    rwa [UInt32.le_iff_toNat_le, used, capacity]
  change ¬(UInt32.ofNat cap - (UInt32.ofNat w - UInt32.ofNat r) < UInt32.ofNat packet) ↔ _
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ valid,
      used, capacity, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

end AsyncC

#print axioms AsyncC.tile
#print axioms AsyncC.admission
#print axioms AsyncC.render
#print axioms AsyncC.pull
#print axioms AsyncC.push_admission
