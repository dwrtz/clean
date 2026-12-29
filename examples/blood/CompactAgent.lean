
namespace CLean.Compact
open Lean Elab Term Short Adaptive
set_option maxRecDepth 16384

/- Infer the order of the shifted probes and the optional scalar precheck.
   As in Five, the comparison indices are independent of the load offsets.
   The complete C file must still round-trip, including the sampler. -/
elab "parseCompact " src:ident : term => do
  let s ← captured src.getId
  let ty := Lean.mkConst ``Plan
  if !has s "compact_mask" then return mkApp (mkConst ``Option.none [.zero]) ty
  let [_,body,tail] := s.splitOn "while (n - i >= " | throwError "expected vector and scalar loops"
  let limit ← numberAfter ("limit " ++ body) "limit "
  let stop ← numberAfter ("stop " ++ tail) "stop "
  let incoming := if has body "incoming = 0;" then ``Carry.zero else ``Carry.pending
  let final := if has tail "return total + 0;" then ``Carry.zero else ``Carry.pending
  let a := mkApp7 (mkConst ``Plan.mk) (toExpr (has s "vpaddq_u8(hi, lo)")) (mkNatLit limit)
    (← Five.probes body) (mkConst incoming) (mkNatLit stop) (toExpr (has tail "else if"))
    (mkConst final)
  return mkApp2 (mkConst ``Option.some [.zero]) ty a

/-- Keep the previous 512-start sampler and thresholds fixed. Route short
    inputs to the same scanner as dense blocks. -/
def policy : Option Plan → Selector
  | none => ⟨none,.dense⟩
  | some _ => ⟨some ⟨513,.dense,512,1,1,[⟨true,4,.dense⟩,⟨false,3,.pair⟩]⟩,.first⟩

macro "checkFilter " code:ident : tactic => `(tactic| (
  apply Five.certify (parseFive $code)
  · rfl
  · rfl
  · first | rfl | fail "five-byte filter does not round-trip"
  constructor <;> first | decide +kernel | fail "invalid five-byte filter"))

theorem verified : Contract shortScalar shortNeon fiveCode firstCode pairCode endsCode
    routerCode compactCode := by
  apply certify (parseCompact compactCode) (policy (parseCompact compactCode))
  · first | rfl | fail "unrecognized header binding"
  · intro path
    cases path with
    | dense => exact Five.verified
    | first => checkFilter firstCode
    | pair => checkFilter pairCode
    | ends => checkFilter endsCode
  · first | rfl | fail "compact scan and selector must round-trip"
  · first | exact True.intro | constructor <;> decide +kernel
  intro a eq
  cases eq <;> (
    constructor
    · constructor
      · first | decide +kernel | fail "five-byte block needs 68 accessible bytes"
      · first | decide +kernel | fail "probe exceeds five-byte span"
      · first | decide +kernel | fail "probe compares the wrong key byte"
      · first | decide +kernel | fail "probes must cover every key byte"
      · first | decide +kernel | fail "incoming borrow must propagate"
      · decide +kernel
      · decide +kernel
    · first | decide +kernel | fail "packed high half must follow the low half"
    · first | decide +kernel | fail "tail must visit exactly the legal starts"
    · first | decide +kernel | fail "pending line must count at the last legal start")

end CLean.Compact
