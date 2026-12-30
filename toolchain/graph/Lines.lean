import Contract

namespace CLean.Certificate

/-- Render a line at a time. Never copy or normalize the prefix again. -/
def suffix : List String → String
  | [] => ""
  | a::xs => "\n" ++ (a ++ suffix xs)

def text : List String → String
  | [] => ""
  | a::xs => a ++ suffix xs

theorem linear (xs : List String) : text xs = String.intercalate "\n" xs := by
  have step (ys : List String) (acc : String) :
      acc ++ suffix ys = String.intercalate "\n" (acc :: ys) := by
    induction ys generalizing acc with
    | nil => simp only [suffix,String.append_empty]; rfl
    | cons y ys ih =>
      change acc ++ suffix (y::ys) = String.intercalate "\n" ((acc ++ "\n" ++ y) :: ys)
      rw [← ih]
      simp [suffix,String.append_assoc]
  cases xs with
  | nil => rfl
  | cons x xs => exact step xs x

theorem matchText (s : String) (xs : List String) (e : s = text xs) :
    s = String.intercalate "\n" xs := e.trans (linear xs)

end CLean.Certificate

namespace CLean.Certificate
open Numeric

/-- The input is checked once, independently of every scheduled program. -/
def Initial (s : Spec) (src : String) := s.valid ∧ src = C.original s

theorem specialize (s : Spec) (src dst : String) (es : List Edit)
    (i : Initial s src) (steps : chain s (base s) es)
    (bytes : dst = C.render s (es.foldl change (base s))) :
    Contract s src dst :=
  certify s src dst s es rfl i.1 i.2 steps bytes

end CLean.Certificate
