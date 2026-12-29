
namespace CLean.Short
open Lean Elab Term Simd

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

/- Bounded parser for trees of lane-wise ORs. Any proposed expression
   is still checked by rendering the complete header in the kernel. -/
private def maskExpr : Nat → String → TermElabM (Expr × String)
  | 0, _ => throwError "mask expression too deep"
  | fuel+1, s => do
    if s.startsWith "m.val[" then
      let some i := (s.drop 6 |>.take 1).toNat? | throwError "expected vector index"
      if h : i < 4 then
        return (mkApp (mkConst ``MaskExpr.vec) (toExpr (⟨i,h⟩ : Fin 4)), s.drop 8)
      throwError "vector index outside four-vector load"
    if s.startsWith "vorrq_u8(" then
      let (a, rest) ← maskExpr fuel (s.drop "vorrq_u8(".length)
      let (b, rest) ← maskExpr fuel (rest.drop 2)
      return (mkApp2 (mkConst ``MaskExpr.union) a b, rest.drop 1)
    throwError "unsupported OR expression"

private def guardExpr (s : String) : TermElabM Expr := do
  if !has s "vmaxvq_u8" then return mkConst ``Guard.never
  let [_,rest] := s.splitOn "uint8x16_t any = " | throwError "unsupported reduction"
  let (e, _) ← maskExpr 16 rest
  let incoming := if has s "!0 && !vmaxvq" then ``Carry.zero else ``Carry.pending
  return mkApp3 (mkConst ``Guard.empty) (toExpr (has s "w > 1 &&")) (mkConst incoming) e

elab "parseShort " src:ident : term => do
  let scalar ← captured ``shortScalar
  let vector ← captured src.getId
  let fused := has vector "vld1q_u8_x4"
  let isa ← if fused then do
      let guard ← guardExpr vector
      pure (mkApp2 (mkConst ``ISA.fused) guard (toExpr (has vector "short_scan(")))
    else pure (Lean.mkConst (if has vector "vld1q_u8_x2" then ``ISA.neon else ``ISA.avx2))
  let reduction := if has vector Reduction.words.init then ``Reduction.words else ``Reduction.lanes
  let anchor := if fused then "(p + i + j + " else "(p + j + "
  let offset ← if has vector anchor then numberAfter vector anchor else pure 0
  let hits ← numberAfter vector "hi << "
  let lf ← if fused then pure hits else numberAfter vector "b << "
  let borrow := if has vector "_subborrow_u64(0," || has vector "incoming = 0;" then ``Carry.zero else ``Carry.pending
  let final := if has scalar "return total + 0;" then ``Carry.zero else ``Carry.pending
  return mkApp7 (mkConst ``Program.mk) isa (mkConst reduction) (mkNatLit offset)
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
  · first | decide +kernel | fail "unterminated matching line must count"
  · first | decide +kernel | fail "empty block cannot skip an incoming match"
  · first | decide +kernel | fail "empty test must cover all 64 lanes"))

theorem verified : Contract shortScalar shortVector := by verifyShort shortVector
theorem neon : Contract shortScalar shortNeon := by verifyShort shortNeon

end CLean.Short
