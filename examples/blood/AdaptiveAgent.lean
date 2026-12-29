
namespace CLean.Adaptive
open Lean Elab Term Short
set_option maxRecDepth 16384

/- Only the byte-exact render of a parse and the kernel's type check
   carry authority. The parser can be replaced by the proposer. -/
private def pathOf (line : String) : TermElabM Expr := do
  for (name,ctor) in [("count_five",``Path.dense), ("five_first",``Path.first),
      ("five_pair",``Path.pair), ("five_ends",``Path.ends)] do
    if has line ("return " ++ name ++ "(") then return mkConst ctor
  throwError "unknown five-byte callee"

elab "parseAdaptive " src:ident : term => do
  let s ← captured src.getId
  let lines := s.splitOn "\n"
  let [last] := lines.filter (·.startsWith "    return ") |
    throwError "expected one final dispatch"
  let sample ← if has s "for (size_t i" then do
    let [guard] := lines.filter (·.startsWith "    if (n < ") |
      throwError "expected one sample guard"
    let checks := lines.filter fun l => l.startsWith "    if (" && has l " >= "
    let rules ← checks.mapM fun line => do
      return mkApp3 (mkConst ``Rule.mk) (toExpr (has line "(pairs"))
        (mkNatLit (← numberAfter line " >= ")) (← pathOf line)
    let pr := mkApp6 (mkConst ``Prefix.mk) (mkNatLit (← numberAfter guard "n < "))
      (← pathOf guard) (mkNatLit (← numberAfter s "0; i < "))
      (mkNatLit (← numberAfter s "p + i + ")) (mkNatLit (← numberAfter s "vceqq_u8(b.val[k], vdupq_n_u8(key["))
      (← Meta.mkListLit (mkConst ``Rule) rules)
    pure (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Prefix) pr)
  else pure (mkApp (mkConst ``Option.none [.zero]) (mkConst ``Prefix))
  return mkApp2 (mkConst ``Selector.mk) sample (← pathOf last)

macro "proveCallee " code:ident : tactic => `(tactic| (
  apply Five.certify (parseFive $code)
  · rfl
  · rfl
  · first | rfl | fail "callee does not round-trip"
  constructor <;> first | decide +kernel | fail "invalid five-byte callee"))

theorem verified : Contract shortScalar shortNeon fiveCode firstCode pairCode endsCode
    routerCode adaptiveCode := by
  apply certify (parseAdaptive adaptiveCode)
  · first | rfl | fail "unrecognized header binding"
  · intro path
    cases path with
    | dense => exact Five.verified
    | first => proveCallee firstCode
    | pair => proveCallee pairCode
    | ends => proveCallee endsCode
  · first | rfl | fail "adaptive dispatch must round-trip and pass the full span"
  first
  | exact True.intro
  | refine Valid.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · first | decide +kernel | fail "sample requires whole blocks"
    · first | decide +kernel | fail "guard permits a shifted overread"
    · first | decide +kernel | fail "probe offset exceeds literal"
    · first | decide +kernel | fail "sample reads beyond key"
    · first | decide +kernel | fail "sample compares the wrong key byte"
    · first | decide +kernel | fail "guard exceeds signed literal range"
    · first | decide +kernel | fail "threshold exceeds signed literal range"

end CLean.Adaptive
