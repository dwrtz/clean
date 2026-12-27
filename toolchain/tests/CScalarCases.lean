import CScalar

namespace CLean.CScalar.Tests

def limit := 2^64 - 1
def input : Nat → UInt64
  | 0 => 0
  | _ => UInt64.ofNat limit

def lt : Expr := .bin .lt (.arg 0) (.arg 1)
def select : Expr := .ite lt (.arg 1) (.lit 17)
def choose : Fn := ⟨"cl_choose",["x","y"],select⟩

-- Equal widths do not collapse unsigned ranks. The false arm still
-- decides the common type when only the true arm runs.
example : check .ulong 2 (.bin .bor (.arg 0) (.arg 1)) = some (.word .ulong) ∧
    check .ullong 2 (.bin .bor (.arg 0) (.arg 1)) = some (.word .ullong) ∧
    check .ulong 2 (.bin .bor (.lit 0) (.arg 1)) = some (.word .ullong) ∧
    check .ulong 2 select = some (.word .ullong) := by decide

example : run .ulong 2 input lt = some ⟨.int,1⟩ ∧
    run .ulong 2 input select = some ⟨.word .ullong,limit⟩ ∧
    call .ulong choose input = some ⟨.word .ulong,limit⟩ ∧
    call .ullong choose input = some ⟨.word .ullong,limit⟩ ∧
    call .ulong choose (fun _ => 0) = some ⟨.word .ulong,17⟩ := by decide

example : run .ulong 2 input (.bin .sub (.arg 0) (.lit 1)) = some ⟨.word .ullong,limit⟩ ∧
    run .ulong 2 input (.bin .add (.arg 1) (.lit 1)) = some ⟨.word .ullong,0⟩ ∧
    run .ulong 2 input (.bin .mul (.arg 1) (.arg 1)) = some ⟨.word .ulong,1⟩ ∧
    run .ulong 2 input (.bin .bxor (.arg 1) (.arg 1)) = some ⟨.word .ulong,0⟩ := by decide

-- Out-of-scope names and oversized literals are rejected even in the
-- unchosen arm. Comparison results cannot feed a word operation.
example : run .ulong 2 input (.ite lt (.arg 0) (.arg 2)) = none ∧
    run .ulong 2 input (.ite lt (.arg 0) (.lit (2^64))) = none ∧
    run .ulong 2 input (.bin .add lt (.arg 1)) = none ∧
    call .ulong { choose with body := lt } input = none := by decide

example (abi : Rank) : Program abi [choose] (emitC [choose]) := emitted abi (by decide)
example (abi : Rank) (ρ : Nat → UInt64) : Defined abi 2 ρ (.lit 17) :=
  (emitted abi (fs := [choose]) (by decide)).safe choose (by simp) ρ _ (.no .refl)

end CLean.CScalar.Tests
