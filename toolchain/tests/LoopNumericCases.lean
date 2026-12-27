import LoopNumeric

open CLean.Vector CLean.Loop

private def x : Expr := .load ⟨0, .fixed 2, 1⟩
private def a : Expr := .scalar 0
private def b : Expr := .scalar 1

-- A faulty frontend must not be able to assign a different expression
-- tree to *the same printed tokens*. Preserve precedence and association.
example : (Expr.bin .mul (.bin .add x a) b).valid 2 1 = false := by decide
example : (Expr.bin .add x (.bin .sub a b)).valid 2 1 = false := by decide
example : (Expr.bin .mul x (.bin .mul a b)).valid 2 1 = false := by decide
example : (Expr.bin .mul (.group (.bin .sub x a)) b).valid 2 1 = true := by decide
example : (Expr.bin .sub (.bin .sub x a) b).valid 2 1 = true := by decide
example : (Expr.bin .add x (.bin .mul a b)).valid 2 1 = true := by decide
example : (Expr.bin .add x b).valid 1 1 = false := by decide
example : CLean.Loops.words "#include <stdint.h>\nx+=a" ≠
    CLean.Loops.words "#include <stdint.h>\nx+ =a" := by decide

-- In-place, lane-1 compaction plus scaling. The snapshot proof must
-- account for overlap of earlier/later rows, including a short tail.
private def compact : CLean.Vector.Kernel :=
  ⟨.u64, 11, 1, [⟨.fixed 2, 2, true⟩], 1, ⟨0, .fixed 1, 0⟩, none, .bin .mul x a⟩

private theorem ok : CLean.Vector.Correct compact := CLean.Vector.sound (by rfl)
private theorem input : CLean.Vector.Inputs compact 11 1 := by
  exact ⟨by decide, by decide, by decide⟩

example (args : Nat → UInt64) (initial : Heap UInt64) :
    vectorized u64 args compact 11 1 4 initial = CLean.Vector.run u64 args compact 11 1 initial :=
  ok.vectorize u64 args initial input (by decide)

example : ∃ span, compact.spans[0]? = some span ∧
    InBounds ⟨0, .fixed 2, 1⟩ span 11 1 10 := by
  have tail := ok.lane input (width := 4) (block := 2) (lane := 2)
    (by decide) (by decide) (by decide)
  exact tail.2.2.2.2 ⟨0, .fixed 2, 1⟩ List.mem_cons_self
