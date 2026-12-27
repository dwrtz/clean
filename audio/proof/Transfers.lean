
/- Appended to the checked translation of audio/src/transfers.h. Buffer
   numbers follow pointer argument order. Heap indices count float samples.
   A stride of one models the stereo loop's absent stride parameter. -/
open CLean.Loop

/-- Pin the signatures, contracts and assignments independently of the
    translator. A safe copy with the wrong channel order must fail here. -/
theorem transfer_layout :
    Translation.program = [
      ⟨"cl_stereo", .f32, "n", "", "i", ["a", "b", "in"], cl_stereo⟩,
      ⟨"cl_gather", .f32, "n", "step", "i", ["out", "src"], cl_gather⟩,
      ⟨"cl_scatter", .f32, "n", "step", "i", ["out", "src"], cl_scatter⟩] ∧
    cl_stereo = ⟨1048576, 1,
      [⟨.fixed 1, 1, true⟩, ⟨.fixed 1, 1, true⟩, ⟨.fixed 2, 2, false⟩],
      [⟨⟨0, .fixed 1, 0⟩, some ⟨2, .fixed 2, 0⟩⟩,
       ⟨⟨1, .fixed 1, 0⟩, some ⟨2, .fixed 2, 1⟩⟩]⟩ ∧
    cl_gather = ⟨512, 64, [⟨.fixed 1, 1, true⟩, ⟨.stride, 1, false⟩],
      [⟨⟨0, .fixed 1, 0⟩, some ⟨1, .stride, 0⟩⟩]⟩ ∧
    cl_scatter = ⟨512, 64, [⟨.stride, 1, true⟩, ⟨.fixed 1, 1, false⟩],
      [⟨⟨0, .stride, 0⟩, some ⟨1, .fixed 1, 0⟩⟩]⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {α : Type} (zero : α) (initial : Heap α) {n step : Nat}

/-- The two outputs are the even and odd samples of the original input.
    This bound covers both a fixed tile and a full-capacity ring push. -/
theorem cl_stereo_spec (hn : n ≤ 1048576) :
    (∀ i < n, run zero cl_stereo n 1 initial 0 i = initial 2 (i * 2) ∧
              run zero cl_stereo n 1 initial 1 i = initial 2 (i * 2 + 1)) ∧
    (∀ buf j, 2 ≤ buf ∨ n ≤ j → run zero cl_stereo n 1 initial buf j = initial buf j) := by
  have ok : Inputs cl_stereo n 1 := ⟨hn, by decide, by decide⟩
  constructor
  · intro i hi
    constructor
    · simpa [Copy.value, Access.index, Factor.value] using cl_stereo_correct.value
        (c := ⟨⟨0, .fixed 1, 0⟩, some ⟨2, .fixed 2, 0⟩⟩)
        zero initial ok (by simp [transfer_layout.2.1]) hi
    · simpa [Copy.value, Access.index, Factor.value] using cl_stereo_correct.value
        (c := ⟨⟨1, .fixed 1, 0⟩, some ⟨2, .fixed 2, 1⟩⟩)
        zero initial ok (by simp [transfer_layout.2.1]) hi
  · intro buf j outside
    apply cl_stereo_correct.frame zero initial ok
    intro c hc i hi hb
    simp [transfer_layout.2.1] at hc
    rcases hc with rfl | rfl <;> simp [Access.index, Factor.value] at hb ⊢ <;> omega

/-- Gather snapshots exactly one interleaved channel into a scratch plane. -/
theorem cl_gather_spec (hn : n ≤ 512) (lo : 0 < step) (hi : step ≤ 64) :
    (∀ i < n, run zero cl_gather n step initial 0 i = initial 1 (i * step)) ∧
    (∀ buf j, buf ≠ 0 ∨ n ≤ j → run zero cl_gather n step initial buf j = initial buf j) := by
  have ok : Inputs cl_gather n step := ⟨hn, lo, hi⟩
  constructor
  · intro i h
    simpa [Copy.value, Access.index, Factor.value] using cl_gather_correct.value
      (c := ⟨⟨0, .fixed 1, 0⟩, some ⟨1, .stride, 0⟩⟩)
      zero initial ok (by simp [transfer_layout.2.2.1]) h
  · intro buf j outside
    apply cl_gather_correct.frame zero initial ok
    intro c hc i h hb
    simp [transfer_layout.2.2.1] at hc
    subst c
    simp [Access.index, Factor.value] at hb ⊢
    omega

/-- Scatter publishes only this channel's worker results. Other lanes
    and the suffix of the caller's buffer retain their original samples. -/
theorem cl_scatter_spec (hn : n ≤ 512) (lo : 0 < step) (hi : step ≤ 64) :
    (∀ i < n, run zero cl_scatter n step initial 0 (i * step) = initial 1 i) ∧
    (∀ buf j, buf ≠ 0 ∨ j % step ≠ 0 ∨ n * step ≤ j →
      run zero cl_scatter n step initial buf j = initial buf j) := by
  have ok : Inputs cl_scatter n step := ⟨hn, lo, hi⟩
  constructor
  · intro i h
    simpa [Copy.value, Access.index, Factor.value] using cl_scatter_correct.value
      (c := ⟨⟨0, .stride, 0⟩, some ⟨1, .fixed 1, 0⟩⟩)
      zero initial ok (by simp [transfer_layout.2.2.2]) h
  · intro buf j outside
    apply cl_scatter_correct.frame zero initial ok
    intro c hc i h hb
    simp [transfer_layout.2.2.2] at hc
    subst c
    simp [Access.index, Factor.value] at hb ⊢
    intro eq
    subst j
    rcases outside with other | lane | tail
    · exact other hb.symm
    · exact lane (by simp)
    · exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right h lo) tail
