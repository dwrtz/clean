import Std

/- A small x86-64 C17 expression model. Inputs are unsigned bytes, promoted to
   int without loss. All supported arithmetic takes place in signed int.
   eval uses unbounded integers. It is meaningful for C only together with Safe. -/
namespace Byte

inductive Expr where
  | a | b | localD
  | lit (n : Nat)
  | neg (x : Expr)
  | sub (x y : Expr)
  | add (x y : Expr)
  | lt (x y : Expr)
  | ge (x y : Expr)
  | gt (x y : Expr)
  | le (x y : Expr)
  | choose (c x y : Expr)

def fits (v : Int) : Prop := -2147483648 ≤ v ∧ v ≤ 2147483647

def eval (a b d : Int) : Expr → Int
  | .a => a
  | .b => b
  | .localD => d
  | .lit n => ↑n
  | .neg x => -eval a b d x
  | .sub x y => eval a b d x - eval a b d y
  | .add x y => eval a b d x + eval a b d y
  | .lt x y => if eval a b d x < eval a b d y then 1 else 0
  | .ge x y => if eval a b d x ≥ eval a b d y then 1 else 0
  | .gt x y => if eval a b d x > eval a b d y then 1 else 0
  | .le x y => if eval a b d x ≤ eval a b d y then 1 else 0
  | .choose c x y =>
    if eval a b d c = 0 then eval a b d y else eval a b d x

-- Every evaluated intermediate must fit, even if the final value would fit.
def safe (a b d : Int) : Expr → Prop
  | .a => fits a
  | .b => fits b
  | .localD => fits d
  | .lit n => fits (↑n)
  | .neg x => safe a b d x ∧ fits (-eval a b d x)
  | .sub x y => safe a b d x ∧ safe a b d y ∧ fits (eval a b d x - eval a b d y)
  | .add x y => safe a b d x ∧ safe a b d y ∧ fits (eval a b d x + eval a b d y)
  | .lt x y | .ge x y | .gt x y | .le x y => safe a b d x ∧ safe a b d y
  | .choose c x y =>
    safe a b d c ∧ (if eval a b d c = 0 then safe a b d y else safe a b d x)

structure Body where
  initial : Expr
  result : Expr

-- With no local declaration, the frontend uses an unreachable dummy slot initialized to 0.
def distance (body : Body) : Prop :=
  ∀ x y : Fin 256,
    let a : Int := x.val
    let b : Int := y.val
    let d := eval a b 0 body.initial
    safe a b 0 body.initial ∧ safe a b d body.result ∧
    eval a b d body.result = (↑(a - b).natAbs : Int)

end Byte

namespace Byte

def extracted : Body := ⟨(.sub .a .b), (.choose (.lt .localD (.lit 0)) (.neg .localD) .localD)⟩

theorem implementation_checked : distance extracted := by
  intro x y
  have hx := x.isLt
  have hy := y.isLt
  simp [extracted, safe, eval, fits]
  all_goals (repeat' first | omega | split)

#print axioms implementation_checked
end Byte
