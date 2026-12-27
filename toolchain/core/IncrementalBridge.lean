-- Reuse the original M9 one-cell proofs in the assembled certificate.
-- A shadow is an ordered hash map of exactly the first j source slots.
namespace Inc
open Project F_table_put CL
abbrev Image (o : Obj) (n j : Nat) (x y : Buf) := Moved o n j x y

theorem skip {o : Obj} {n j : Nat} {x y : Buf} (h : Image o n j x y)
    (zero : o.f_keys.buf.data j = 0) : Image o n (j+1) x y := moved_skip h zero

theorem missing {o : Obj} {n j : Nat} {x y : Buf} (h : Image o n j x y)
    (ord : Ordered o.f_keys.buf) (hj : j < o.f_keys.buf.size) (nz : o.f_keys.buf.data j ≠ 0)
    (v : Nat) : ¬ Entry x y n (o.f_keys.buf.data j) v := next_absent h ord hj nz v

theorem copy_one {o : Obj} {n j z : Nat} {x y : Buf} (h : Image o n j x y)
    (kw : o.f_keys.buf.data j ≤ maxWord) (vw : o.f_values.buf.data j ≤ maxWord)
    (nz : o.f_keys.buf.data j ≠ 0) (s : Stop x (o.f_keys.buf.data j) z)
    (zero : x.data z = 0) (absent : ∀ v, ¬ Entry x y n (o.f_keys.buf.data j) v) :
    Image o n (j+1) (x.put z (o.f_keys.buf.data j)) (y.put z (o.f_values.buf.data j)) :=
  moved_add h kw vw nz s zero absent
end Inc
