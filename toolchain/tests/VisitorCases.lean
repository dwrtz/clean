import VisitorSource

open CLean CLean.Arena CLean.Visitor

namespace VisitorCases

-- Shared argument slots are revisited. The conditional needs all four
-- parent phases. Check decimal emission of the largest 64-bit literal too.
def records : State 6 := ⟨6, fun i => match i.val with
  | 0 => argRecord 0
  | 1 => argRecord 1
  | 2 => litRecord 18446744073709551615
  | 3 => binRecord .le 0 1
  | 4 => binRecord .band 0 2
  | _ => iteRecord 3 4 1⟩

def body : Expr :=
  .ite (.bin .le (.arg 0) (.arg 1)) (.bin .band (.arg 0) (.lit 18446744073709551615)) (.arg 1)

theorem describes : Describes records 5 body := by
  have x : Describes records 0 (.arg 0) := .arg (v := 0) (by rfl)
  have y : Describes records 1 (.arg 1) := .arg (v := 1) (by rfl)
  have n : Describes records 2 (.lit 18446744073709551615) :=
    .lit (v := 18446744073709551615) (by rfl)
  have g : Describes records 3 (.bin .le (.arg 0) (.arg 1)) :=
    .bin (x := 0) (y := 1) (by rfl) x y
  have a : Describes records 4 (.bin .band (.arg 0) (.lit 18446744073709551615)) :=
    .bin (x := 0) (y := 2) (by rfl) x n
  exact .ite (x := 3) (y := 4) (z := 1) (by rfl) g a y

theorem valid : Valid records := by
  constructor
  · decide
  intro j _
  obtain ⟨i,h⟩ := j
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +revert
  | _+6 => omega

def out := collect records (ArenaC.traverse records 5 6).events

example : out = expected body := (describes.outputs valid).2
example (ρ : Nat → UInt64) :
    TextEval .lean 2 ρ out.lean false (body.eval ρ) :=
  (describes.semantics valid (arity := 2) (by decide) ρ).2.1

#guard out.c == "((v0 <= v1) ? (v0 & 18446744073709551615ULL) : v1)"
#guard out.lean == "(if (v0 ≤ v1) then (v0 &&& (18446744073709551615 : UInt64)) else v1)"
#guard out.trace ==
  "op 63 0\nop 316 1\narg 0\narg 1\nop 38 0\narg 0\nlit 18446744073709551615\narg 1\n"
#guard out.proposal ==
  "(.ite (.bin .le (.arg 0) (.arg 1)) (.bin .band (.arg 0) (.lit 18446744073709551615)) (.arg 1))"
#guard termUnit [⟨"cl_fn",["a","b"],body⟩] ==
  "[⟨\"cl_fn\", [\"a\", \"b\"], " ++ out.proposal ++ "⟩]"

-- A depth equal to the root index rejects before invoking the callback.
#guard (ArenaC.traverse records 5 5).ok == false
#guard collect records (ArenaC.traverse records 5 5).events == empty

example : decode 63 = none := by decide
example : decode 512 = none := by decide
example : decode 513 = none := by decide
example : decode 317 = some .eq := by decide

end VisitorCases
