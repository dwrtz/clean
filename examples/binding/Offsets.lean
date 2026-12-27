namespace Offsets

theorem inBounds (column stride : UInt32) :
    ¬outside column stride ↔ column.toNat < stride.toNat := by
  change ¬(stride ≤ column) ↔ _
  rw [UInt32.le_iff_toNat_le, Nat.not_le]

theorem address (base : UInt64) (row stride column : UInt32)
    (fits : base.toNat + row.toNat * stride.toNat + column.toNat < 2^64) :
    (offset base row stride column).toNat =
      base.toNat + row.toNat * stride.toNat + column.toNat := by
  have product : row.toNat * stride.toNat < 2^64 := by omega
  have start : base.toNat + row.toNat * stride.toNat < 2^64 := by omega
  unfold offset
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
      UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt product, Nat.mod_eq_of_lt start, Nat.mod_eq_of_lt fits]

end Offsets
