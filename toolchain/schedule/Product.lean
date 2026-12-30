import Grid
namespace CLean.Product
open CLean.Grid

inductive Axis | i | j | k deriving DecidableEq
open Axis
abbrev Point := Axis → Nat
abbrev Bytes := Nat → UInt8
abbrev Spec := Point → Bytes → Bytes → Nat → Nat → Nat
def natural := [i,j,k]

/-- An update to one output cell, projected out of the array of accumulators. -/
def term (d : Point) (a b : Bytes) (r c : Nat) (x : Point) :=
  if x i = r then if x j = c then
    (a (x i * d k + x k)).toNat * (b (x k * d j + x j)).toNat
  else 0 else 0

def trace (d : Point) (q : List Axis) := events d q (fun _ => 0)
def run (q : List Axis) : Spec := fun d a b r c => total (trace d q) (term d a b r c)
def dot : Spec := fun d a b r c =>
  total (List.range (d k)) fun t => (a (r*d k+t)).toNat * (b (t*d j+c)).toNat

theorem pointBounds (q : List Axis) (valid : q.Perm natural) (d x : Point)
    (live : x ∈ trace d q) : ∀ u, x u < d u := by
  have h := interchange d q natural valid (valid.nodup_iff.mpr (by decide)) (fun _ => 0)
  have mem := h.mem_iff.mp live
  simp only [natural, events, List.mem_flatMap, List.mem_range, List.mem_singleton] at mem
  obtain ⟨r,hr,c,hc,t,ht,rfl⟩ := mem
  intro u
  cases u <;> simp [Grid.set,hr,hc,ht]

theorem address (r c rows cols : Nat) (hr : r < rows) (hc : c < cols)
    (m : rows < 2^30) (n : cols < 2^30) :
    r*cols+c < rows*cols ∧ 8*(rows*cols) < 2^64 := by
  have h := Nat.mul_le_mul_right cols (show r+1 ≤ rows by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  have := Nat.mul_le_mul (Nat.le_of_lt m) (Nat.le_of_lt n)
  omega

theorem separate (r c s t cols : Nat) (hc : c < cols) (ht : t < cols) :
    r*cols+c = s*cols+t ↔ r = s ∧ c = t := by
  constructor
  · intro h
    have rs : r = s := by
      rcases Nat.lt_trichotomy r s with less | same | more
      · have := Nat.mul_le_mul_right cols (show r+1 ≤ s by omega)
        rw [Nat.add_mul,Nat.one_mul] at this; omega
      · exact same
      · have := Nat.mul_le_mul_right cols (show s+1 ≤ r by omega)
        rw [Nat.add_mul,Nat.one_mul] at this; omega
    subst s
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem zeroed (d : Point) (r c : Nat) (hr : r < d i) (hc : c < d j) :
    r*d j+c ∈ List.range (d i*d j) := by
  have := Nat.mul_le_mul_right (d j) (show r+1 ≤ d i by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  exact List.mem_range.mpr (by omega)

private theorem factorIf {α : Type} (p : Prop) [Decidable p] (xs : List α) (f : α → Nat) :
    total xs (fun x => if p then f x else 0) = if p then total xs f else 0 := by
  by_cases h : p <;> simp [h,totalZero]

theorem exactDot (q : List Axis) (valid : q.Perm natural) (d : Point) (a b : Bytes)
    (r c : Nat) (hr : r < d i) (hc : c < d j) :
    run q d a b r c = dot d a b r c := by
  have h := interchange d q natural valid (valid.nodup_iff.mpr (by decide)) (fun _ => 0)
  unfold run trace
  rw [totalPerm h]
  simp only [natural,events,totalFlat,totalCons,show ∀ f : Point → Nat, total [] f = 0 from
    fun _ => rfl, Nat.add_zero,term,Grid.set]
  simp only [show Axis.i ≠ Axis.k by decide, show Axis.j ≠ Axis.k by decide,
    show Axis.i ≠ Axis.j by decide, ↓reduceIte, factorIf]
  rw [single _ _ _ List.nodup_range, if_pos (List.mem_range.mpr hr),
      single _ _ _ List.nodup_range, if_pos (List.mem_range.mpr hc)]
  rfl

private theorem bounded (xs : List Nat) (f : Nat → Nat) (small : ∀ t, f t ≤ 255*255) :
    total xs f ≤ xs.length * (255*255) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := small x
    rw [totalCons,List.length_cons]
    omega

/-- Partial sums are monotone in the length of the actual reordered trace. -/
theorem noWrap (q : List Axis) (valid : q.Perm natural) (d : Point) (a b : Bytes)
    (r c : Nat) (hr : r < d i) (hc : c < d j) (hk : d k < 2^30)
    (xs ys : List Point) (cut : trace d q = xs ++ ys) :
    total xs (term d a b r c) < 2^64 := by
  have h := exactDot q valid d a b r c hr hc
  rw [run,cut,totalAppend,dot] at h
  have byte (x : UInt8) : x.toNat ≤ 255 := by have := x.toNat_lt; omega
  have t := bounded (List.range (d k)) (fun z =>
    (a (r*d k+z)).toNat * (b (z*d j+c)).toNat)
    (fun _ => Nat.mul_le_mul (byte _) (byte _))
  rw [List.length_range] at t
  omega

end CLean.Product

namespace CLean.Product
open CLean.Grid Axis

def varName : Axis → String | .i => "i" | .j => "j" | .k => "k"
def extent : Axis → String | .i => "rows" | .j => "cols" | .k => "inner"

def nest (pad : String) : List Axis → String
  | [] => pad ++ "out[i*cols+j] += (uint64_t)a[i*inner+k] * b[k*cols+j];\n"
  | axis::axes =>
    let v := varName axis
    pad ++ "for (size_t " ++ v ++ " = 0; " ++ v ++ " < " ++ extent axis ++
    "; ++" ++ v ++ ") {\n" ++ nest (pad ++ "    ") axes ++ pad ++ "}\n"

def render (order : List Axis) :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  "static inline void product(size_t rows, size_t cols, size_t inner,\n" ++
  "        const uint8_t *a, const uint8_t *b, uint64_t *out) {\n" ++
  "    for (size_t h = 0; h < rows*cols; ++h) out[h] = 0;\n" ++
  nest "    " order ++ "}\n"

def Safe (d : Point) (x : Point) :=
  x i * d k + x k < d i * d k ∧ x k * d j + x j < d k * d j ∧
  x i * d j + x j < d i * d j ∧
  8*(d i*d j) < 2^64 ∧ d i*d k < 2^64 ∧ d k*d j < 2^64

def update (d : Point) (a b : Bytes) (dst : Nat) (x : Point) :=
  if x i * d j + x j = dst then
    (a (x i * d k + x k)).toNat * (b (x k * d j + x j)).toNat
  else 0

/-- Projecting each flat-array write onto one destination also works for
    every prefix of the trace, before the other cells are complete. -/
theorem projected (q : List Axis) (valid : q.Perm natural) (d : Point)
    (a b : Bytes) (r c : Nat) (hc : c < d j) (xs : List Point)
    (sub : ∀ x ∈ xs, x ∈ trace d q) :
    total xs (update d a b (r*d j+c)) = total xs (term d a b r c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := pointBounds q valid d x (sub x (by simp)) j
    rw [totalCons, totalCons, ih (fun y hy => sub y (List.mem_cons_of_mem x hy))]
    simp only [update,term,separate _ _ _ _ _ h hc]
    by_cases e : x i = r <;> simp [e]

theorem outputSize (d : Point) (lim : ∀ u, d u < 2^30) : 8*(d i*d j) < 2^64 := by
  have := Nat.mul_le_mul (Nat.le_of_lt (lim i)) (Nat.le_of_lt (lim j))
  omega

theorem memory (q : List Axis) (valid : q.Perm natural)
    (d : Point) (lim : ∀ u, d u < 2^30) (x : Point) (live : x ∈ trace d q) :
    Safe d x := by
  have h := pointBounds q valid d x live
  have := address _ _ _ _ (h i) (h k) (lim i) (lim k)
  have := address _ _ _ _ (h k) (h j) (lim k) (lim j)
  have := address _ _ _ _ (h i) (h j) (lim i) (lim j)
  unfold Safe
  omega

def Implements (spec : Spec) (src : String) :=
  ∃ q, src = render q ∧ q.Perm natural ∧
    ∀ d : Point, (∀ u, d u < 2^30) →
      8*(d i*d j) < 2^64 ∧ (∀ x ∈ trace d q, Safe d x) ∧
      ∀ a b r c, r < d i → c < d j →
        r*d j+c ∈ List.range (d i*d j) ∧
        total (trace d q) (update d a b (r*d j+c)) = spec d a b r c ∧
        ∀ xs ys, trace d q = xs ++ ys → total xs (update d a b (r*d j+c)) < 2^64

def Contract (spec : Spec) (scalar proposed : String) :=
  scalar = render natural ∧ Implements spec scalar ∧ Implements spec proposed

theorem sound (spec : Spec) (goal : spec = dot) (src : String) (q : List Axis)
    (text : src = render q) (valid : q.Perm natural) : Implements spec src := by
  subst spec
  refine ⟨q,text,valid,fun d lim => ⟨outputSize d lim,memory q valid d lim,?_⟩⟩
  intro a b r c hr hc
  refine ⟨zeroed d r c hr hc, ?_, ?_⟩
  · rw [projected q valid d a b r c hc _ (fun _ h => h)]
    exact exactDot q valid d a b r c hr hc
  · intro xs ys cut
    rw [projected q valid d a b r c hc xs (by
      intro x h
      rw [cut]
      exact List.mem_append_left _ h)]
    exact noWrap q valid d a b r c hr hc (lim k) xs ys cut

theorem certify (spec : Spec) (scalar proposed : String) (q : List Axis)
    (goal : spec = dot) (base : scalar = render natural)
    (valid : q.Perm natural) (text : proposed = render q) :
    Contract spec scalar proposed :=
  ⟨base,sound spec goal scalar natural base (.refl _),sound spec goal proposed q text valid⟩

end CLean.Product
