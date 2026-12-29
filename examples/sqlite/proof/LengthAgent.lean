
namespace SQLite.Native
open Lean Elab Term

/- Supply the plan only. Both headers must round-trip in verify. -/
elab "classifyPlan" : term => do
  let .defnInfo info ← getConstInfo ``candidateLanes | throwError "missing lanes"
  let .lit (.strVal s) := info.value | throwError "missing source text"
  let signed : Bool := (s.splitOn "vcltq_s8").length > 1
  let [_,rest] := s.splitOn "_mm512_mask_loadu_epi8(_mm512_set1_epi8("
    | throwError "unsupported masked load"
  let some n := (rest.takeWhile Char.isDigit).toNat? | throwError "expected masked fill byte"
  let flag := if signed then ``Bool.true else ``Bool.false
  return mkApp2 (mkConst ``Plan.mk) (mkConst flag) (mkApp (mkConst ``UInt8.ofNat) (mkNatLit n))

set_option maxRecDepth 8192 in
theorem checked : Contract candidateKernel candidateLanes := by
  apply verify classifyPlan
  · first | rfl | fail "unsupported length loop"
  · first | rfl | fail "unsupported lane operations"
  · first | decide +kernel | fail "masked fill must be the neutral byte 1"

end SQLite.Native
