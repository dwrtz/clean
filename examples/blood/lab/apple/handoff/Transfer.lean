/-- A returning worker relinquishes precisely one live slot. In particular
    a different worker's return cannot retire a live producer. -/
theorem cl_release_spec (active returning : UInt64) :
    let a := active.toNat
    let r := returning.toNat
    let left := (cl_release active returning).toNat
    left = (if r = 0 then a else a - 1) ∧
    (r ≤ 1 → r ≤ a → left + r = a ∧ (left = 0 ↔ a = r)) := by
  have h : (cl_release active returning).toNat =
      if returning.toNat = 0 then active.toNat else active.toNat - 1 := by
    unfold cl_release
    have bound := UInt64.toNat_lt active
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat]
    repeat' split
    all_goals simp only [UInt64.toNat_sub, UInt64.toNat_ofNat] at * <;> omega
  refine ⟨h, ?_⟩
  intro hr ha
  rw [h]
  split <;> omega

/-- A claim removes the exact size of the local batch. The publication
    indices of the unclaimed suffix agree after the head moves. -/
theorem cl_left_spec (ready taken : UInt64) :
    let r := ready.toNat
    let n := taken.toNat
    let left := (cl_left ready taken).toNat
    left = r - n ∧ (0 < n → n ≤ r → r ≤ 64 →
      left + n = r ∧ left < r ∧
      ∀ head i : Nat, i < left →
        ((head + n) % 64 + i) % 64 = (head + (n + i)) % 64 ∧
        ∀ j : Nat, j < n → (head + j) % 64 ≠ (head + (n + i)) % 64) := by
  have h : (cl_left ready taken).toNat = ready.toNat - taken.toNat := by
    unfold cl_left
    have bound := UInt64.toNat_lt ready
    simp only [UInt64.le_iff_toNat_le]
    split <;> simp only [UInt64.toNat_sub, UInt64.toNat_ofNat] <;> omega
  refine ⟨h, ?_⟩
  intro hn hr hcap
  refine ⟨by omega, by omega, ?_⟩
  intro head i hi
  exact ⟨by omega, by intro j hj; omega⟩
