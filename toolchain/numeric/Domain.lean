import Grid
namespace CLean.Numeric
open CLean.Grid

abbrev Point := Nat → Nat

inductive Mode | dot | squared | binary32 deriving DecidableEq, Repr

/-- Zero means unit stride. A positive code n selects strides[n-1]. -/
structure Use where
  axis : Nat
  stride : Nat
  reverse : Bool
  deriving DecidableEq, Repr

structure Spec where
  mode : Mode
  outer : List Nat
  x : Nat
  sums : List Nat
  k : Nat
  a : List Use
  b : List Use
  deriving DecidableEq, Repr

def Spec.outputs (s : Spec) := s.outer ++ [s.x]
def Spec.reductions (s : Spec) := s.sums ++ [s.k]
def Spec.axes (s : Spec) := s.outputs ++ s.reductions
def Spec.valid (s : Spec) :=
  s.axes == List.range s.axes.length && !s.a.isEmpty && !s.b.isEmpty &&
  (s.a ++ s.b).all (fun t => decide (t.axis < s.axes.length ∧ t.stride ≤ 2*s.axes.length))

def volume (d : Point) : List Nat → Nat
  | [] => 1
  | i::is => d i * volume d is

def dense (d p : Point) : List Nat → Nat
  | [] => 0
  | i::is => volume d is * p i + dense d p is

def Use.scale (u : Use) (strides : Point) :=
  if u.stride = 0 then 1 else strides (u.stride-1)

def Use.pos (d p : Point) (u : Use) :=
  if u.reverse then d u.axis - 1 - p u.axis else p u.axis

def address (d strides p : Point) : List Use → Nat
  | [] => 0
  | u::us => u.pos d p * u.scale strides + address d strides p us

def maximum (d strides : Point) : List Use → Nat
  | [] => 0
  | u::us => (d u.axis-1) * u.scale strides + maximum d strides us

/-- The object sizes are supplied by the caller. Empty domains take no
    input loads. All index computations use 64-bit size_t. -/
structure Fits (s : Spec) (d strides : Point) : Prop where
  dims : ∀ i ∈ s.axes, d i < 2^30
  outputs : volume d s.outputs < 2^60
  count : volume d s.reductions ≤ 65536
  left : maximum d strides s.a < 2^60
  right : maximum d strides s.b < 2^60

theorem boundedRead (d strides p : Point) (us : List Use)
    (live : ∀ u ∈ us, p u.axis < d u.axis) :
    address d strides p us ≤ maximum d strides us := by
  induction us with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    have h := live u (by simp)
    have bound : u.pos d p ≤ d u.axis-1 := by unfold Use.pos; split <;> omega
    exact Nat.add_le_add (Nat.mul_le_mul_right _ bound)
      (ih fun t ht => live t (List.mem_cons_of_mem _ ht))

theorem unchanged (d p z : Point) (axes : List Nat) (occur : z ∈ events d axes p)
    (i : Nat) (outside : i ∉ axes) : z i = p i := by
  induction axes generalizing p with
  | nil => simp [events] at occur; rw [occur]
  | cons a axes ih =>
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp occur
    simp only [List.mem_cons, not_or] at outside
    rw [ih _ h outside.2]
    simp [Grid.set,outside.1]

theorem coordinates (d p z : Point) (axes : List Nat) (occur : z ∈ events d axes p)
    (i : Nat) (live : i ∈ axes) : z i < d i := by
  induction axes generalizing p with
  | nil => contradiction
  | cons a axes ih =>
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp occur
    by_cases present : i ∈ axes
    · exact ih _ h present
    · have eq := (List.mem_cons.mp live).resolve_right present
      subst i
      rw [unchanged _ _ _ axes h a present]
      simpa [Grid.set] using List.mem_range.mp hj

theorem rangeBlocks (n m : Nat) :
    (List.range n).flatMap (fun i => (List.range m).map (fun j => m*i+j)) =
      List.range (n*m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have offset (a b : Nat) :
        (List.range b).map (fun j => a+j) = List.range' a b := by
      induction b with
      | zero => simp
      | succ b h => rw [List.range_succ,List.map_append,h,List.range'_1_concat]; rfl
    rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton,offset,Nat.mul_comm m,
        Nat.succ_mul,List.range_eq_range',List.range_eq_range']
    simpa using (List.range'_append (s:=0) (m:=n*m) (n:=m) (step:=1))

/-- Exactly one output write per destination. This rules out collisions
    for the full rectangular storage layout, including singleton axes. -/
theorem destinations (d p : Point) (axes : List Nat) (unique : axes.Nodup) :
    (events d axes p).map (fun z => dense d z axes) = List.range (volume d axes) := by
  induction axes generalizing p with
  | nil => rfl
  | cons i axes ih =>
    rw [List.nodup_cons] at unique
    rw [events, List.map_flatMap,volume,← rangeBlocks]
    congr 1
    funext j
    rw [← ih (Grid.set p i j) unique.2, List.map_map]
    apply List.map_congr_left
    intro z hz
    rw [dense,unchanged _ _ _ axes hz i unique.1]
    simp [Grid.set]

/-- Partition an interval into complete tiles followed by at most one
    smaller tile. A width zero denotes one unsplit loop. -/
def bands {α : Type} (w : Nat) (xs : List α) : List (List α) :=
  if w = 0 ∨ xs.length ≤ w then [xs]
  else xs.take w :: bands w (xs.drop w)
termination_by xs.length
decreasing_by simp_all; omega

theorem flattenBands {α β : Type} (w : Nat) (xs : List α) (f : α → List β) :
    (bands w xs).flatMap (fun ys => ys.flatMap f) = xs.flatMap f := by
  rw [bands]
  split
  · simp
  · rw [List.flatMap_cons,flattenBands w (xs.drop w),← List.flatMap_append,
        List.take_append_drop]
termination_by xs.length
decreasing_by simp_all; omega

theorem interval (n base w : Nat) (pos : 0 < w) (more : base < n)
    (span : n < 2^30) (cap : w ≤ 4096) :
    base < min n (base+w) ∧ min n (base+w) ≤ n ∧
    min n (base+w)-base ≤ w ∧ base+w < 2^64 := by omega

theorem vectorWindow (n i w : Nat) (start : i ≤ n) (guard : w ≤ n-i)
    (j : Nat) (slot : j < w) : i+j < n ∧ i+w ≤ n := by omega

end CLean.Numeric
