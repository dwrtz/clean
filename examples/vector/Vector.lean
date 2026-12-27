open CLean.Loop CLean.Vector

/-- The result holds for every pair of primitive operations, including
    separately rounded binary32 multiply and add. Buffer 0 is x, 1 is y. -/
theorem cl_axpy_spec {α : Type} (ops : Ops α) (alpha : α) (initial : Heap α)
    {n : Nat} (hn : n ≤ 65536) :
    cl_axpy.ty = .f32 ∧
    (∀ i < n, CLean.Vector.run ops (fun _ => alpha) cl_axpy n 1 initial 1 i =
      ops.add (initial 1 i) (ops.mul alpha (initial 0 i))) ∧
    (∀ b j, b ≠ 1 ∨ n ≤ j →
      CLean.Vector.run ops (fun _ => alpha) cl_axpy n 1 initial b j = initial b j) ∧
    ∀ width > 0, vectorized ops (fun _ => alpha) cl_axpy n 1 width initial =
      CLean.Vector.run ops (fun _ => alpha) cl_axpy n 1 initial := by
  have ok : CLean.Vector.Inputs cl_axpy n 1 := ⟨hn, by decide, by decide⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    simpa [cl_axpy, Translation.program, CLean.Vector.Kernel.value, CLean.Vector.Kernel.body,
      Expr.eval, Op.apply, Access.index, Factor.value] using
      cl_axpy_correct.value ops (fun _ => alpha) initial ok hi
  · intro b j hj
    apply cl_axpy_correct.frame _ _ _ ok
    intro i hi hb
    change 1 = b at hb
    change i * 1 + 0 ≠ j
    omega
  · exact fun _ hw => cl_axpy_correct.vectorize ops (fun _ => alpha) initial ok hw

/-- Strided reads and an explicitly grouped expression using wrapping
    arithmetic. Coefficients 0 and 1 are the bias and gain. -/
theorem cl_mix_spec (initial : Heap UInt32) (bias gain : UInt32) {n step : Nat}
    (hn : n ≤ 4096) (hs : 0 < step) (hm : step ≤ 64) :
    cl_mix.ty = .u32 ∧ Translation.program[1].scalars = ["bias", "gain"] ∧
    ∀ i < n, CLean.Vector.run u32 (fun j => if j = 0 then bias else gain)
      cl_mix n step initial 1 i = (initial 0 (i * step) - bias) * gain + initial 1 i := by
  have ok : CLean.Vector.Inputs cl_mix n step := ⟨hn, hs, hm⟩
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  simpa [cl_mix, Translation.program, CLean.Vector.Kernel.value, CLean.Vector.Kernel.body,
    Expr.eval, Op.apply, u32, Access.index, Factor.value] using
    cl_mix_correct.value u32 (fun j => if j = 0 then bias else gain) initial ok hi
