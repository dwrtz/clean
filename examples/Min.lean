theorem cl_min_spec (x y : UInt64) :
    cl_min x y ≤ x ∧ cl_min x y ≤ y ∧ (cl_min x y = x ∨ cl_min x y = y) := by
  unfold cl_min
  split
  · exact ⟨UInt64.le_refl _, by assumption, Or.inl rfl⟩
  · next h => exact ⟨(UInt64.le_total x y).resolve_left h, UInt64.le_refl _, Or.inr rfl⟩
