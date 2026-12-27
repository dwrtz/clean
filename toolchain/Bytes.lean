open CLean.Loop

/-- The driver calls this with the length including the string terminator.
    The bound is the byte capacity of a slot in struct audits. -/
theorem cl_copy_name_spec (initial : Heap UInt8) {n : Nat} (hn : n ≤ 96) :
    (∀ i < n, run 0 cl_copy_name n 1 initial 0 i = initial 1 i) ∧
    (∀ b i, b ≠ 0 ∨ n ≤ i → run 0 cl_copy_name n 1 initial b i = initial b i) := by
  have ok : Inputs cl_copy_name n 1 := ⟨hn, by decide, by decide⟩
  let copy : Copy := ⟨⟨0, .fixed 1, 0⟩, some ⟨1, .fixed 1, 0⟩⟩
  have body : cl_copy_name.body = [copy] := rfl
  constructor
  · intro i hi
    simpa [copy, Copy.value, Access.index, Factor.value] using
      cl_copy_name_correct.value 0 initial (c := copy) ok (by simp [body]) hi
  · intro b i outside
    apply cl_copy_name_correct.frame 0 initial ok
    intro c hc j hj hb
    simp [body] at hc
    subst c
    simp [copy, Access.index, Factor.value] at hb ⊢
    omega
