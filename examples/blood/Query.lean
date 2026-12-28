theorem cl_ge_spec (x threshold : UInt64) :
    cl_ge x threshold ≠ 0 ↔ threshold.toNat ≤ x.toNat := by
  simp [cl_ge, UInt64.le_iff_toNat_le]

theorem cl_decimal_spec (x byte : UInt64)
    (h : x.toNat < 10^14) (lo : 48 ≤ byte.toNat) (hi : byte.toNat ≤ 57) :
    (cl_decimal x byte).toNat = x.toNat * 10 + (byte.toNat - 48) := by
  have ge : (48 : UInt64) ≤ byte := by
    rw [UInt64.le_iff_toNat_le]
    exact lo
  unfold cl_decimal
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ ge]
  simp only [UInt64.toNat_ofNat]
  omega
