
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

elab "parseShort " src:ident : term => do
  let scalar ← captured ``shortScalar
  let vector ← captured src.getId
  let isa := if has vector "vld1q_u8_x2" then ``ISA.neon else ``ISA.avx2
  let reduction := if has vector Reduction.words.init then ``Reduction.words else ``Reduction.lanes
  let offset ← if has vector "(p + j + " then numberAfter vector "(p + j + " else pure 0
  let hits ← numberAfter vector "hi << "
  let lf ← numberAfter vector "b << "
  let borrow := if has vector "_subborrow_u64(0," || has vector "incoming = 0;" then ``Carry.zero else ``Carry.pending
  let final := if has scalar "return total + 0;" then ``Carry.zero else ``Carry.pending
  return mkApp6 (mkApp (mkConst ``Program.mk) (mkConst isa)) (mkConst reduction) (mkNatLit offset)
    (mkNatLit hits) (mkNatLit lf) (mkConst borrow) (mkConst final)

set_option maxRecDepth 8192
macro "verifyShort " src:ident : tactic => `(tactic| (
  apply certify (parseShort $src)
  · first | rfl | fail "unsupported scalar syntax: header does not round-trip"
  · first | rfl | fail "unsupported SIMD syntax: header does not round-trip"
  constructor
  · first | decide +kernel | fail "high hit bit must map to lane 32"
  · first | decide +kernel | fail "high LF bit must map to lane 32"
  · first | decide +kernel | fail "shifted load exceeds the exact span"
  · first | decide +kernel | fail "incoming borrow must propagate"
  · first | decide +kernel | fail "unterminated matching line must count"))

theorem verified : Contract shortScalar shortVector := by verifyShort shortVector
theorem neon : Contract shortScalar shortNeon := by verifyShort shortNeon

end CLean.Short
