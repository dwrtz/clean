/-- A decimal pair denotes a number between 00 and 15. -/
def Service (a b : Nat) : Prop :=
  48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ 10*(a-48)+(b-48) ≤ 15

/-- Three decimal characters denote a latency in the closed interval 800..999. -/
def Millis (a b c : Nat) : Prop :=
  48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ 48 ≤ c ∧ c ≤ 57 ∧
  800 ≤ 100*(a-48)+10*(b-48)+(c-48) ∧ 100*(a-48)+10*(b-48)+(c-48) ≤ 999

private theorem interval (x k n : UInt64) (safe : k.toNat + n.toNat < 2^64) :
    x - k < n ↔ k.toNat ≤ x.toNat ∧ x.toNat < k.toNat + n.toNat := by
  rw [UInt64.lt_iff_toNat_lt]
  by_cases ge : k ≤ x
  · rw [UInt64.toNat_sub_of_le _ _ ge]
    rw [UInt64.le_iff_toNat_le] at ge
    omega
  · rw [UInt64.le_iff_toNat_le] at ge
    have hk : k.toNat < 2^64 := k.toNat_lt
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem digit10 (x : UInt64) :
    x - 48 < 10 ↔ 48 ≤ x ∧ x ≤ 57 := by
  rw [interval _ _ _ (by decide)]
  simp [UInt64.le_iff_toNat_le]
  omega
private theorem digit6 (x : UInt64) :
    x - 48 < 6 ↔ 48 ≤ x ∧ x ≤ 53 := by
  rw [interval _ _ _ (by decide)]
  simp [UInt64.le_iff_toNat_le]
  omega
private theorem digit2 (x : UInt64) :
    x - 56 < 2 ↔ 56 ≤ x ∧ x ≤ 57 := by
  rw [interval _ _ _ (by decide)]
  simp [UInt64.le_iff_toNat_le]
  omega

macro "digits" : tactic =>
  `(tactic| (simp only [digit10, digit6, digit2, UInt64.le_iff_toNat_le,
                ← UInt64.toNat_inj, UInt64.toNat_ofNat]
             repeat' split
             all_goals simp at * <;> omega))

theorem cl_service_spec (a b : UInt64) :
    cl_service a b = 1 ↔ Service a.toNat b.toNat := by
  unfold cl_service Service
  digits

theorem cl_ms_spec (a b c : UInt64) :
    cl_ms a b c = 1 ↔ Millis a.toNat b.toNat c.toNat := by
  unfold cl_ms Millis
  digits
