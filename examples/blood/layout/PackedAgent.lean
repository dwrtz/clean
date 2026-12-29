
namespace CLean.Packed
open Lean Elab Term Short
set_option maxRecDepth 16384

elab "parsePacked " src:ident : term => do
  let s ← captured src.getId
  let ty := Lean.mkConst ``Plan
  if !has s "packed_scan" then return mkApp (mkConst ``Option.none [.zero]) ty
  let d ← if has s "j + " then numberAfter s "j + " else pure 0
  let carry := if has s "incoming = 0;" then ``Carry.zero else ``Carry.pending
  let a := mkApp4 (mkConst ``Plan.mk) (toExpr (has s "hits = compact_mask"))
    (toExpr (has s "nl = compact_mask")) (mkNatLit d) (mkConst carry)
  return mkApp2 (mkConst ``Option.some [.zero]) ty a

theorem verified : Contract shortScalar shortNeon compactCode packedCode := by
  apply certify (parsePacked packedCode) ((parseCompact compactCode).get (by decide +kernel))
    (Compact.policy (parseCompact compactCode))
  · rfl
  · rfl
  · rfl
  · first | rfl | fail "packed scan requires low half first"
  · first | rfl | fail "packed scan must round-trip"
  intro b eq
  cases eq <;> (
    constructor
    · first | rfl | fail "shifted read must fit the final legal vector"
    · first | rfl | fail "packed scan must propagate the incoming borrow")

end CLean.Packed
