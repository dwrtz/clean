import Borrow

open CLean.Proc CLean.Region CLean.Borrow

-- The destination starts at physical index 2. Its logical size is 3.
private def block : Block UInt64 := ⟨4,1,#[11,12,21,22,23],[2]⟩
private def left : Handle := ⟨4,1,0,2⟩
private def right : Handle := ⟨4,1,2,5⟩
private def initial : State := ⟨fun _ => 1, fun _ => 8, fun _ _ => 99⟩
private theorem live : owns block right := by decide
private def start := view live "data" initial
private theorem model : Models block right "data" start := projected live _ _

#guard start.size "data" == 3
#guard start.size "other" == 8
#guard (Expr.get "other" (.lit 3)).eval start == some 99
#guard (Expr.get "data" (.field "i")).eval start == some 22
#guard (Expr.get "data" (.lit 3)).eval start == none
#guard (Expr.get "data" (.get "other" (.lit 8))).eval start == none
#guard (borrow block {right with generation := 0} "data" initial).isNone
#guard (borrow block {right with slot := 5} "data" initial).isNone
#guard (borrow block {right with lo := 0} "data" initial).isNone

example (e : Expr) :
    (Expr.get "data" e).eval start =
      (e.eval start).bind (fun i => CLean.Region.read block right i.toNat) := model.get e

private def program : Program := ⟨["i"], ["data", "other"], []⟩
private def value : Expr := .bin .add (.get "data" (.lit 0)) (.lit 7)
private def changed : Block UInt64 := {block with cells := #[11,12,21,28,23]}
private theorem applied : store block right start (.field "i") value = some changed := by decide

example : ∃ u, Runs program (.store "data" (.field "i") value) start u ∧
    Models changed right "data" u := model.store_run applied program

example : owns changed left ∧ ∀ j, CLean.Region.read changed left j = CLean.Region.read block left j :=
  (store_frame applied).frame left (by decide) (by decide)

example : ¬∃ u, Runs program (.store "data" (.lit 3) value) start u := by
  rw [model.store_iff]
  decide

example : ¬∃ u, Runs program (.store "data" (.lit 1) (.get "data" (.lit 4))) start u := by
  rw [model.store_iff]
  decide

-- A procedure contract proved without any region assumptions.
private theorem copy : Total program (.store "data" (.lit 1) (.get "data" (.lit 0)))
    (fun s => 1 < s.size "data") (fun s u => u.cell "data" 1 = s.cell "data" 0) := by
  intro s bound
  refine ⟨s.write "data" 1 (s.cell "data" 0), .store (i := 1) rfl bound ?_, ?_⟩
  · change (if 0 < s.size "data" then some (s.cell "data" 0) else none) = _
    exact if_pos (by omega)
  · simp [State.write]

-- Reuse it to obtain a physical update on the right while framing the left.
example : ∃ b', CLean.Region.read b' right 1 = some 21 ∧
    ∀ j, CLean.Region.read b' left j = CLean.Region.read block left j := by
  obtain ⟨u,b',_,copied,after,effect⟩ := model.total copy (by decide)
  refine ⟨b', ?_, (effect.frame left (by decide) (by decide)).2⟩
  rw [after.cell 1 (by rw [after.size]; decide), copied]
  rfl
