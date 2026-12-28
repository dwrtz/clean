import Masks

namespace SQLite.Partial
open SQLite.Masks

def active (n : Nat) : UInt64 := ((1 : UInt64) <<< UInt64.ofNat n) - 1

/-- The shift count is checked before forming the mask. Only live lanes
    are enabled, including the case of a single byte at a page boundary. -/
theorem live (n i : Nat) (short : n < 64) :
    (active n).toNat.testBit i = decide (i < n) := by
  have exactShift : ((1 : UInt64) <<< UInt64.ofNat n).toNat = 2^n := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one,
      UInt64.toNat_ofNat_of_lt' (show n < UInt64.size by change n < 2^64; omega),
      Nat.mod_eq_of_lt short, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) short)]
  have enough : 1 ≤ ((1 : UInt64) <<< UInt64.ofNat n) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one, exactShift]
    exact Nat.two_pow_pos n
  rw [active, UInt64.toNat_sub_of_le _ _ enough, exactShift,
    UInt64.toNat_one, Nat.testBit_two_pow_sub_one]

/-- Masked-off lanes are filled with 0x01. That byte contributes no bits
    to the sign, continuation or NUL masks. -/
theorem neutral (p : UInt8 → Bool) (empty : p 1 = false)
    (xs : List UInt8) (k : Nat) :
    movemask p (xs ++ List.replicate k 1) = movemask p xs := by
  have pad : pack p (List.replicate k 1) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, pack, empty, ih]
  unfold movemask
  congr 1
  induction xs with
  | nil => exact pad
  | cons b bs ih => simp [pack, ih]

theorem conclude (prev : Bool) (xs : List UInt8) (short : xs.length < 64) :
    let v := xs ++ List.replicate (64 - xs.length) 1
    v.length = 64 ∧
    (if movemask (· == 0) v = 0 then
       some (xs.length - popcount (skipMask prev v))
     else none) = (block prev xs).map Prod.fst := by
  dsimp only
  refine ⟨by rw [List.length_append, List.length_replicate]; omega, ?_⟩
  rw [neutral (· == 0) (by decide), skipMask, neutral sign (by decide),
      neutral cont (by decide), block, skipMask]
  split <;> rfl

end SQLite.Partial
