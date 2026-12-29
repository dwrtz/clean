import Simd

namespace CLean.Simd

/-- Compare every text lane at a constant displacement against a
    broadcast key byte. Keep the two indices independent during parsing. -/
structure Probe where
  offset : Nat
  index : Nat
  deriving Repr

namespace Probe

def test (p : Probe) (text key : Bytes) (i lane : Nat) :=
  load text (i+p.offset) lane == key p.index

def eval (ps : List Probe) (text key : Bytes) (i : Nat) : Lanes :=
  fun lane => ps.all fun p => p.test text key i lane

def inBounds (ps : List Probe) (w : Nat) :=
  ps.all fun p => decide (p.offset < w ∧ p.index < w)

def aligned (ps : List Probe) := ps.all fun p => p.index == p.offset

def covers (ps : List Probe) (w : Nat) :=
  (List.range w).all fun j => ps.any fun p => p.offset == j

theorem bounds {ps : List Probe} {w : Nat} (valid : inBounds ps w) (p : Probe)
    (mem : p ∈ ps) : p.offset < w ∧ p.index < w :=
  of_decide_eq_true (List.all_eq_true.mp valid p mem)

/-- A conjunction of aligned probes can be scheduled in any order.
    Repeats are harmless. Every key position must be covered. -/
theorem evalExact {ps : List Probe} {w : Nat} (valid : inBounds ps w)
    (same : aligned ps) (every : covers ps w) (text key : Bytes) (i k : Nat) :
    eval ps text key i k =
    (List.range w).all (fun j => text (i+k+j) == key j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval, List.all_eq_true]
  have eq (p : Probe) (mem : p ∈ ps) : p.test text key i k =
      (text (i+k+p.offset) == key p.offset) := by
    have h : p.index = p.offset := beq_iff_eq.mp (List.all_eq_true.mp same p mem)
    simp only [test, load, h, Nat.add_right_comm i p.offset k]
  constructor
  · intro h j hj
    obtain ⟨p, mem, off⟩ := List.any_eq_true.mp (List.all_eq_true.mp every j hj)
    rw [← beq_iff_eq.mp off, ← eq p mem]
    exact h p mem
  · intro h p mem
    rw [eq p mem]
    exact h _ (List.mem_range.mpr (bounds valid p mem).1)

theorem prefixFalse (ps qs : List Probe) (text key : Bytes) (i k : Nat)
    (empty : eval ps text key i k = false) :
    eval (ps ++ qs) text key i k = false := by
  simp only [eval, List.all_append] at *
  rw [empty, Bool.false_and]

end Probe
end CLean.Simd
