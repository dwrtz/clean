
namespace CLean.Short
open Lean Elab Term

/- This extractor is untrusted. Even a deliberately bogus parse would have
   to reproduce every byte of both captured files in the kernel below. -/
private def captured (n : Name) : TermElabM String := do
  let .defnInfo info ← getConstInfo n | throwError "missing source {n}"
  let .lit (.strVal s) := info.value | throwError "expected source literal {n}"
  return s

private def numberAfter (s anchor : String) : TermElabM Nat := do
  let [_,rest] := s.splitOn anchor | throwError "unsupported short kernel near {anchor}"
  let some n := (rest.takeWhile Char.isDigit).toNat? | throwError "expected decimal after {anchor}"
  return n

private def has (s pin : String) : Bool := (s.splitOn pin).length > 1

elab "parseShort" : term => do
  let scalar ← captured ``shortScalar
  let vector ← captured ``shortVector
  let reduction := if has vector Reduction.words.init then ``Reduction.words else ``Reduction.lanes
  let offset ← if has vector "(p + j + " then numberAfter vector "(p + j + " else pure 0
  let hits ← numberAfter vector "hi << "
  let lf ← numberAfter vector "b << "
  let borrow := if has vector "_subborrow_u64(0," then ``Carry.zero else ``Carry.pending
  let final := if has scalar "return total + 0;" then ``Carry.zero else ``Carry.pending
  return mkApp6 (mkConst ``Program.mk) (mkConst reduction) (mkNatLit offset)
    (mkNatLit hits) (mkNatLit lf) (mkConst borrow) (mkConst final)

private def submitted : Program := parseShort

set_option maxRecDepth 8192 in
theorem verified : Contract shortScalar shortVector := by
  apply certify submitted
  · first | rfl | fail "unsupported scalar syntax: header does not round-trip"
  · first | rfl | fail "unsupported AVX2 syntax: header does not round-trip"
  constructor
  · first | decide +kernel | fail "high hit bit must map to lane 32"
  · first | decide +kernel | fail "high LF bit must map to lane 32"
  · first | decide +kernel | fail "shifted load exceeds the exact span"
  · first | decide +kernel | fail "incoming borrow must propagate"
  · first | decide +kernel | fail "unterminated matching line must count"

end CLean.Short
