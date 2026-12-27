import Program
import Emit

namespace CLean

/-- Grammar derivations imply the range and operand invariants used by both
emitters. No separate promise about the AST supplied by the C frontend is
needed once the AST matches the source parse. -/
theorem Derives.well {names p ts e} (d : Derives names p ts e) :
    e.well names.length = true := by
  induction d with
  | lit fits => simp [Expr.well, fits]
  | arg found =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
    simp [Expr.well, lt]
  | group _ ih => exact ih
  | bin _ _ _ _ hx hy ihx ihy => simp [Expr.well, hx, hy, ihx, ihy]
  | ite _ _ _ hg hx hy ihg ihx ihy => simp [Expr.well, hg, hx, hy, ihg, ihx, ihy]

theorem Definitions.unitOK {ts fs} (d : Definitions ts fs) :
    CLean.unitOK fs = true := by
  induction d with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | decl _ _ _ _ body =>
      obtain ⟨root, _, expr⟩ := body
      simp [CLean.unitOK, root, expr.well] at ih ⊢
      exact ih

theorem ParsedProgram.unitOK {ts fs} (h : ParsedProgram ts fs) :
    CLean.unitOK fs = true := h.decls.unitOK

end CLean
