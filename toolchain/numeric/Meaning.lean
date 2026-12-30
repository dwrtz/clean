import Trace
import Rounding
namespace CLean.Numeric
open CLean.Grid

def reads (s : Spec) (d strides : Point) (u : Nat × Nat) :=
  u.1 ≤ maximum d strides s.a ∧ u.2 ≤ maximum d strides s.b

theorem memory (s : Spec) (q : Plan) (d strides p : Point) (good : s.valid)
    (ok : legal s q) (live : p ∈ visits s q d) (u : Nat × Nat)
    (used : u ∈ loads s q d strides p) : reads s d strides u := by
  have l := (visitPerm s q d good ok).mem_iff.mp live
  have r := (sources s q d strides p good ok).1.mem_iff.mp used
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp r
  have nd := validAxes s good
  have every (i : Nat) (h : i ∈ s.axes) : z i < d i := by
    rcases List.mem_append.mp h with left | right
    · have absent : i ∉ s.reductions := by
        intro hi
        exact (List.pairwise_append.mp nd).2.2 i left i hi rfl
      rw [unchanged _ _ _ _ hz _ absent]
      exact coordinates _ _ _ _ l i left
    · exact coordinates _ _ _ _ hz i right
  simp only [Spec.valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at good
  have each (a : Use) (h : a ∈ s.a ++ s.b) : z a.axis < d a.axis := by
    apply every
    rw [good.1.1.1]
    exact List.mem_range.mpr (good.2 a h).1
  exact ⟨boundedRead _ _ _ _ (fun t ht => each t (List.mem_append_left _ ht)),
    boundedRead _ _ _ _ (fun t ht => each t (List.mem_append_right _ ht))⟩

theorem reductionLength (s : Spec) (q : Plan) (d strides p : Point) (good : s.valid)
    (ok : legal s q) :
    (loads s q d strides p).length = volume d s.reductions := by
  have nd : s.reductions.Nodup := rightND (validAxes s good)
  have h := congrArg List.length (destinations d p _ nd)
  rw [(sources s q d strides p good ok).1.length_eq, reference,List.length_map]
  simpa using h

abbrev Bytes := Nat → UInt8
abbrev Words := Nat → UInt32
abbrev Pair := Nat × Nat

def contribution (m : Mode) (a b : Bytes) (u : Pair) :=
  let x := (a u.1).toNat
  let y := (b u.2).toNat
  if m = .squared then (x-y+(y-x))^2 else x*y

private theorem small (m : Mode) (a b : Bytes) (u : Pair) :
    contribution m a b u ≤ 255*255 := by
  have := (a u.1).toNat_lt
  have := (b u.2).toNat_lt
  simp only [contribution, Nat.pow_two]
  split <;> apply Nat.mul_le_mul <;> omega

private theorem budget (m : Mode) (a b : Bytes) (xs : List Pair) :
    total xs (contribution m a b) ≤ xs.length * (255*255) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    have := small m a b u
    rw [totalCons,List.length_cons]
    omega

theorem noWrap (s : Spec) (q : Plan) (d strides p : Point) (good : s.valid)
    (ok : legal s q) (fits : Fits s d strides) (a b : Bytes)
    (xs ys : List Pair) (cut : loads s q d strides p = xs ++ ys) :
    total xs (contribution s.mode a b) < 2^32 := by
  have h := reductionLength s q d strides p good ok
  rw [cut,List.length_append] at h
  have := fits.count
  have := budget s.mode a b xs
  omega

def products (a b : Words) (u : Pair) :=
  Float32.decode (a u.1) * Float32.decode (b u.2)

def exactFP (a b : Words) (xs : List Pair) :=
  (xs.map (products a b)).foldl Float32.step 0

/-- Reproducibility is parametric in the implementation of the scalar
    rounded operation. This also covers the sign of a rounded zero. -/
def bits (op : UInt32 → UInt32 → UInt32 → UInt32) (a b : Words) (xs : List Pair) :=
  xs.foldl (fun acc u => op acc (a u.1) (b u.2)) 0

def agrees (s : Spec) (xs ys : List Pair) :=
  (s.mode ≠ .binary32 → ∀ a b, total xs (contribution s.mode a b) =
                              total ys (contribution s.mode a b)) ∧
  (s.mode = .binary32 → ∀ a b : Words,
    (∀ op, bits op a b xs = bits op a b ys) ∧
    exactFP a b xs = exactFP a b ys ∧
    let ts := ys.map (products a b)
    let err := 2*(exactFP a b xs - ts.foldl (· + ·) 0);
    -Float32.errorBudget 0 ts ≤ err ∧ err ≤ Float32.errorBudget 0 ts)

def refines (s : Spec) (p q : Plan) :=
  ∀ d strides x,
    (loads s q d strides x).Perm (loads s p d strides x) ∧
    (s.mode = .binary32 → loads s q d strides x = loads s p d strides x)

theorem transform (s : Spec) (good : s.valid) (p : Plan) (e : Edit)
    (hp : legal s p) (hq : legal s (change p e)) : refines s p (change p e) := by
  intro d st x
  have l := sources s _ d st x good hp
  have r := sources s _ d st x good hq
  exact ⟨r.1.trans l.1.symm, fun fp => (r.2 fp).trans (l.2 fp).symm⟩

theorem compose (s : Spec) (good : s.valid) (p : Plan) (es : List Edit)
    (hp : legal s p) (valid : chain s p es) : refines s p (es.foldl change p) := by
  induction es generalizing p with
  | nil => exact fun _ _ _ => ⟨.refl _,fun _ => rfl⟩
  | cons e es ih =>
    simp only [chain,Bool.and_eq_true] at valid
    intro d st x
    have left := transform s good p e hp valid.1 d st x
    have right := ih _ valid.1 valid.2 d st x
    exact ⟨right.1.trans left.1, fun fp => (right.2 fp).trans (left.2 fp)⟩

theorem values (s : Spec) (good : s.valid) (es : List Edit) (valid : chain s (base s) es)
    (d strides x : Point) :
    agrees s (loads s (es.foldl change (base s)) d strides x) (reference s d strides x) := by
  have h := compose s good _ es (start s) valid d strides x
  rw [readTrace _ _ _ _ _ (start s)] at h
  constructor
  · exact fun _ _ _ => totalPerm h.1 _
  · intro fp a b
    rw [h.2 fp]
    exact ⟨fun _ => rfl,rfl, Float32.forward _ 0⟩

end CLean.Numeric
