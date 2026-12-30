/-- Admit exactly the nonempty batches of up to four that fit. The C
    subtraction is guarded even on an invalid incoming count. -/
theorem cl_room_spec (used batch : UInt64) :
    (cl_room used batch).toNat =
      if 1 ≤ batch.toNat ∧ batch.toNat ≤ 4 ∧ used.toNat + batch.toNat ≤ 64
      then 1 else 0 := by
  unfold cl_room
  simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat]
  repeat' split
  all_goals simp_all <;> omega

/-- A valid pair maps to its index in the ring. Invalid coordinates
    return the one-past sentinel without evaluating the addition. -/
theorem cl_slot_spec (head offset : UInt64) :
    (cl_slot head offset).toNat =
      if head.toNat < 64 ∧ offset.toNat < 64
      then (head.toNat + offset.toNat) % 64 else 64 := by
  unfold cl_slot
  simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.toNat_ofNat]
  repeat' split
  all_goals simp_all [UInt64.toNat_sub, UInt64.toNat_add] <;> omega
