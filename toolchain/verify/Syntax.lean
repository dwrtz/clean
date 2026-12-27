import Std

namespace CLean

inductive Op where
  | bor | bxor | band | eq | ne | lt | gt | le | ge | add | sub | mul
  deriving Repr, DecidableEq, BEq

def Op.level : Op → Nat
  | .bor => 1
  | .bxor => 2
  | .band => 3
  | .eq | .ne => 4
  | .lt | .gt | .le | .ge => 5
  | .add | .sub => 6
  | .mul => 7

def Op.test : Op → Bool
  | .eq | .ne | .lt | .gt | .le | .ge => true
  | _ => false

def Op.c : Op → String
  | .bor => "|"
  | .bxor => "^"
  | .band => "&"
  | .eq => "=="
  | .ne => "!="
  | .lt => "<"
  | .gt => ">"
  | .le => "<="
  | .ge => ">="
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

inductive Expr where
  | lit (n : Nat)
  | arg (i : Nat)
  | bin (op : Op) (x y : Expr)
  | ite (g x y : Expr)
  deriving Repr, DecidableEq, BEq

def Expr.condition : Expr → Bool
  | .bin op _ _ => op.test
  | _ => false

structure Fn where
  name : String
  params : List String
  body : Expr
  deriving Repr, DecidableEq, BEq

inductive Tok where
  | lit (n : Nat)
  | id (s : String)
  | op (o : Op)
  | lp | rp | q | colon
  | comma | lb | rb | semi
  deriving Repr, DecidableEq, BEq

end CLean
