open CLean.Loop

/-- Discard the first element of each pair, in place. Source values refer
    to the original array. The suffix must remain untouched. -/
theorem cl_compact_spec (initial : Heap UInt32) {n : Nat} (hn : n ≤ 1024) :
    (∀ j < n, run 0 cl_compact n 1 initial 0 j = initial 0 (j * 2 + 1)) ∧
    (∀ j ≥ n, run 0 cl_compact n 1 initial 0 j = initial 0 j) := by
  have ok : Inputs cl_compact n 1 := ⟨hn, by decide, by decide⟩
  let copy : Copy := ⟨⟨0, .fixed 1, 0⟩, some ⟨0, .fixed 2, 1⟩⟩
  have body : cl_compact.body = [copy] := rfl
  constructor
  · intro j hj
    simpa [copy, Copy.value, Access.index, Factor.value] using
      cl_compact_correct.value 0 initial (c := copy) ok (by simp [body]) hj
  · intro j hj
    apply cl_compact_correct.frame 0 initial ok
    intro c hc i hi _
    simp [body] at hc
    subst c
    simpa [copy, Access.index, Factor.value] using Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hj)

/-- Exactly the first n bytes change to zero. -/
theorem cl_clear_spec (initial : Heap UInt8) {n : Nat} (hn : n ≤ 4096) (j : Nat) :
    run 0 cl_clear n 1 initial 0 j = if j < n then 0 else initial 0 j := by
  have ok : Inputs cl_clear n 1 := ⟨hn, by decide, by decide⟩
  let fill : Copy := ⟨⟨0, .fixed 1, 0⟩, none⟩
  have body : cl_clear.body = [fill] := rfl
  split
  · next hj =>
      simpa [fill, Copy.value, Access.index, Factor.value] using
        cl_clear_correct.value 0 initial (c := fill) ok (by simp [body]) hj
  · apply cl_clear_correct.frame 0 initial ok
    intro c hc i hi _
    simp [body] at hc
    subst c
    simp [fill, Access.index, Factor.value]
    omega
