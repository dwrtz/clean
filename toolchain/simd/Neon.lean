import Simd

namespace CLean.Simd

/- A pairwise add concatenates the two source vectors and adds neighboring
   lanes modulo 256. The three stages reduce each group of eight independently.
   At the last stage vpadd(d,d) repeats its result. A low 32-bit lane on
   little-endian AArch64 selects the first four bytes in address order. -/
def pair (v : Nat → Nat) (i : Nat) := (v (2*i) + v (2*i+1)) % 256

def packedByte (f : Lanes) (group : Nat) :=
  let v := fun j => if f (8*group+j) then 2^j else 0
  pair (pair (pair v)) 0

theorem packedByteExact (f : Lanes) (g : Nat) :
    packedByte f g = weighted (fun j => f (8*g+j)) 8 := by
  have h := Nat.mod_eq_of_lt (noSaturation (fun j => f (8*g+j)))
  rw [← h]
  simp only [packedByte, pair, Nat.reduceMul, Nat.reduceAdd, Nat.mod_add_mod,
    Nat.add_mod_mod, weighted, Nat.zero_add, Nat.add_assoc]

def pairMask (f : Lanes) :=
  packedByte f 0 + 256 * packedByte f 1 +
    65536 * (packedByte f 2 + 256 * packedByte f 3)

theorem pairExact (f : Lanes) : pairMask f = pack 32 f := by
  rw [← neonExact]
  simp only [pairMask, packedByteExact, neonMask, bits16, Nat.reduceMul, Nat.zero_add,
    ← Nat.add_assoc, Nat.reduceAdd]

/-- An expression over four NEON comparison vectors. Each lane is
    either zero or 255, so OR and a nonzero unsigned maximum act as
    Boolean disjunctions. Leaves index entire 16-byte vectors. -/
inductive MaskExpr
  | vec (n : Fin 4)
  | union (a b : MaskExpr)
  deriving Repr

namespace MaskExpr

def render : MaskExpr → String
  | .vec n => "m.val[" ++ toString n.val ++ "]"
  | .union a b => "vorrq_u8(" ++ a.render ++ ", " ++ b.render ++ ")"

def eval (f : Lanes) (lane : Nat) : MaskExpr → Bool
  | .vec n => f (16*n.val+lane)
  | .union a b => eval f lane a || eval f lane b

def contains (n : Fin 4) : MaskExpr → Bool
  | .vec i => i == n
  | .union a b => contains n a || contains n b

def complete (e : MaskExpr) := (List.finRange 4).all (fun n => contains n e)
def nonzero (e : MaskExpr) (f : Lanes) := (List.range 16).any fun i => eval f i e

private theorem covered {n : Fin 4} {f : Lanes} {j : Nat} (e : MaskExpr)
    (inside : contains n e) (zero : eval f j e = false) : f (16*n.val+j) = false := by
  induction e with
  | vec i => simp [contains] at inside; subst i; exact zero
  | union a b ha hb =>
    rw [contains, Bool.or_eq_true] at inside
    rw [eval, Bool.or_eq_false_iff] at zero
    exact inside.elim (fun h => ha h zero.1) (fun h => hb h zero.2)

theorem allZero (e : MaskExpr) (f : Lanes) (every : e.complete)
    (none : e.nonzero f = false) : ∀ i < 64, f i = false := by
  intro i hi
  let n : Fin 4 := ⟨i/16,by omega⟩
  have mem : ∀ k : Fin 4, k ∈ List.finRange 4 := by decide +kernel
  have h : contains n e := List.all_eq_true.mp every n (mem n)
  have z := List.any_eq_false.mp none (i%16) (List.mem_range.mpr (by omega))
  have r := covered (f:=f) (j:=i%16) e h (by simpa using z)
  rwa [show 16*n.val+i%16=i by dsimp [n]; omega] at r

end MaskExpr
end CLean.Simd
