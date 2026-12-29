
namespace CLean.Five
open Lean Elab Term Simd Short

/- A proposed sequence of shifted compare-and-AND operations. Index and
   displacement are read independently. The kernel checks the full render
   and the proposition, so this parser need not be trusted. -/
private def probes (s : String) : TermElabM Expr := do
  let pieces := (s.splitOn "y = vld1q_u8_x4(p + i + ").drop 1
  let items ← pieces.mapM fun part => do
    let some off := (part.takeWhile Char.isDigit).toNat? | throwError "missing displacement"
    let j ← numberAfter part "key["
    return mkApp2 (mkConst ``Probe.mk) (mkNatLit off) (mkNatLit j)
  Meta.mkListLit (mkConst ``Probe) items

elab "parseFive " src:ident : term => do
  let s ← captured src.getId
  let limit ← numberAfter s "while (n - i >= "
  let (left,right) ← match s.splitOn "uint8x16_t any = " with
    | [all] => pure (all, "")
    | [a,b] => pure (a,b)
    | _ => throwError "only one early exit is supported"
  let guard ← guardExpr s
  let borrow := if has s "incoming = 0;" then ``Carry.zero else ``Carry.pending
  return mkApp5 (mkConst ``Plan.mk) (mkNatLit limit) (← probes left) guard (← probes right)
    (mkConst borrow)

set_option maxRecDepth 8192
theorem verified : Contract shortScalar shortNeon fiveCode := by
  apply certify (parseFive fiveCode)
  · rfl
  · rfl
  · first | rfl | fail "unsupported five-byte syntax: header does not round-trip"
  constructor
  · first | decide +kernel | fail "five-byte block needs 68 accessible bytes"
  · first | decide +kernel | fail "probe exceeds five-byte span"
  · first | decide +kernel | fail "probe compares the wrong key byte"
  · first | decide +kernel | fail "probes must cover every key byte"
  · first | decide +kernel | fail "incoming borrow must propagate"
  · first | decide +kernel | fail "early exit cannot skip an incoming match"
  · first | decide +kernel | fail "early exit must cover all 64 lanes"

end CLean.Five
