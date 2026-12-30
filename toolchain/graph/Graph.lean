import Lines

namespace CLean.Graph
open Numeric CLean.Grid

/-- Indices are zero-based slots in the already computed prefix. -/
inductive Position
  | here | west | east | north | south | half | halfNext
  deriving DecidableEq, Repr
inductive Unary | neg | abs | sqrt | exp deriving DecidableEq, Repr
inductive Binary | add | sub | mul | div | max | min deriving DecidableEq, Repr
inductive Op
  | input (plane : Nat) (pos : Position)
  | literal (n : Nat)
  | unary (f : Unary) (a : Nat)
  | binary (f : Binary) (a b : Nat)
  | dense | sparse | width | odd
  deriving DecidableEq, Repr

inductive Fold | sum | max deriving DecidableEq, Repr
inductive Node
  | map (op : Op)
  | reduce (f : Fold) (a : Nat)
  deriving DecidableEq, Repr

structure DAG where
  nodes : List Node
  results : List Nat
  deriving DecidableEq, Repr

def validOp (n : Nat) : Op → Bool
  | .input b _ => b < 6
  | .literal k => k ≤ 65536
  | .unary _ a => a < n
  | .binary _ a b => a < n && b < n
  | .dense | .sparse | .width | .odd => true

def validNode (n : Nat) : Node → Bool
  | .map op => validOp n op
  | .reduce _ a => a < n

def available (n : Nat) : List Node → Bool
  | [] => true
  | op::rest => validNode n op && available (n+1) rest

def DAG.valid (g : DAG) :=
  available 0 g.nodes && decide (g.nodes.length ≤ 32 ∧ 1 ≤ g.results.length ∧
    g.results.length ≤ 4) && g.results.all (· < g.nodes.length)

theorem prior (n : Nat) (xs : List Node) (ok : available n xs)
    (i : Nat) (h : i < xs.length) : validNode (n+i) xs[i] := by
  induction xs generalizing n i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [available,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [List.getElem_cons_succ,show n+i.succ = n+1+i by omega]
      exact ih _ ok.2 _ _

inductive Group
  | point (ops : List Op)
  | barrier (f : Fold) (a : Nat)

def ungroup : Group → List Node
  | .point ops => ops.map Node.map
  | .barrier f a => [.reduce f a]

def prepend (fuse : Bool) (op : Op) (tail : List Group) : List Group :=
  match fuse,tail with
  | true,.point ops :: rest => .point (op::ops) :: rest
  | _,_ => .point [op] :: tail

def group (fuse : Bool) : List Node → List Group
  | [] => []
  | .map op :: rest => prepend fuse op (group fuse rest)
  | .reduce f a :: rest => .barrier f a :: group fuse rest

theorem grouping (fuse : Bool) (xs : List Node) :
    (group fuse xs).flatMap ungroup = xs := by
  have step (op : Op) (gs : List Group) :
      (prepend fuse op gs).flatMap ungroup = Node.map op :: gs.flatMap ungroup := by
    cases fuse <;> cases gs <;> try rfl
    rename_i g rest
    cases g <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | map op => rw [group,step,ih]
    | reduce f a => simp [group,ungroup,ih]

/-- Arithmetic primitives operate on target bit patterns. The theorem is
    uniform in each pure deterministic implementation, including libm. -/
abbrev Word := UInt32
abbrev Row := Nat → List Word
structure Semantics where
  load : Nat → Position → Nat → Word
  width : Nat
  constant : Nat → Word
  unary : Unary → Word → Word
  binary : Binary → Word → Word → Word
  terms : Bool → Nat → List (Word × Word)

def cell (m : Semantics) (x : Nat) (vs : List Word) : Op → Word
  | .input plane p => m.load plane p x
  | .width => m.constant m.width
  | .odd => m.constant (x%2)
  | .literal n => m.constant n
  | .unary f a => m.unary f (vs.getD a 0)
  | .binary f a b => m.binary f (vs.getD a 0) (vs.getD b 0)
  | op => (m.terms (op == .sparse) x).foldl
      (fun acc t => m.binary .add acc (m.binary .mul t.1 t.2)) 0

def put (m : Semantics) (x : Nat) (vs : List Word) (op : Op) :=
  vs ++ [cell m x vs op]

def collect (m : Semantics) (n : Nat) (row : Row) (f : Fold) (a : Nat) :=
  let get := fun x => (row x).getD a 0
  match f with
  | .sum => (List.range n).foldl (fun acc j => m.binary .add acc (get j)) 0
  | .max => (List.range (n-1)).foldl (fun acc j => m.binary .max acc (get (j+1))) (get 0)

def stage (m : Semantics) (n : Nat) (row : Row) : Node → Row
  | .map op => fun x => put m x (row x) op
  | .reduce f a => fun x => row x ++ [collect m n row f a]

def evaluate (m : Semantics) (n : Nat) (row : Row) : Group → Row
  | .point ops => fun x => ops.foldl (put m x) (row x)
  | .barrier f a => stage m n row (.reduce f a)

theorem fuseMaps (m : Semantics) (n : Nat) (row : Row) (ops : List Op) :
    evaluate m n row (.point ops) = (ops.map Node.map).foldl (stage m n) row := by
  induction ops generalizing row with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons,List.foldl_cons,← ih]
    rfl

theorem refinement (m : Semantics) (n : Nat) (row : Row) (fuse : Bool) (xs : List Node) :
    (group fuse xs).foldl (evaluate m n) row = xs.foldl (stage m n) row := by
  have go (gs : List Group) (init : Row) :
      gs.foldl (evaluate m n) init = (gs.flatMap ungroup).foldl (stage m n) init := by
    induction gs generalizing init with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih]
      cases g with
      | point ops => rw [fuseMaps,ungroup]
      | barrier => rfl
  rw [go,grouping]

theorem allocation (m : Semantics) (n : Nat) (row : Row) (xs : List Node) (j : Nat) :
    (xs.foldl (stage m n) row j).length = (row j).length + xs.length := by
  induction xs generalizing row with
  | nil => simp
  | cons op xs ih =>
    rw [List.foldl_cons,ih]
    cases op <;> simp [stage,put] <;> omega

/-- Each private row has at most 32*512 words, in either layout. -/
def slot (byCell : Bool) (i x : Nat) := if byCell then 32*x+i else 512*i+x

theorem slots (byCell : Bool) (i x j y : Nat) (a : i<32) (b : x<512)
    (c : j<32) (d : y<512) :
    slot byCell i x < 16384 ∧ (slot byCell i x = slot byCell j y ↔ i=j ∧ x=y) := by
  cases byCell <;> simp [slot] <;> omega

theorem spatial (n x : Nat) (h : x < n) :
    x-1<n ∧ min (x+1) (n-1)<n ∧ x/2<n ∧ min (x/2+1) ((n-1)/2)<n := by omega

theorem sparseGather (start stop nnz j k : Nat) (pos : start ≤ j ∧ j < stop)
    (bounds : stop ≤ nnz) (cols : Nat → Nat) (valid : ∀ i<nnz, cols i < k)
    (row rows : Nat) (r : row < rows) :
    j < nnz ∧ row*k + cols j < rows*k := by
  have a := valid j (by omega)
  have b := Nat.mul_le_mul_right k r
  rw [Nat.succ_mul] at b
  omega

inductive Spec
  | graph (g : DAG)
  | metric (s : Numeric.Spec)
  deriving DecidableEq, Repr

inductive Arm
  | plain
  | rows (fuse byCell : Bool) (tile strip : Nat) (parallel : Bool)
  | panel
  | depth (tile strip : Nat) (parallel : Bool)
  deriving DecidableEq, Repr

inductive Axis | rows | cols | depth deriving DecidableEq, Repr
inductive Plan
  | one (a : Arm)
  | switchOn (axis : Axis) (cut : Nat) (small large : Arm)
  deriving DecidableEq, Repr

def Arm.parallel : Arm → Bool
  | .rows _ _ _ _ p | .depth _ _ p => p
  | _ => false

def Arm.fuse : Arm → Bool
  | .rows f _ _ _ _ => f
  | _ => false

def Arm.tiles : Arm → Nat × Nat
  | .rows _ _ t u _ | .depth t u _ => (t,u)
  | _ => (0,0)

def choose (p : Plan) (r n k : Nat) :=
  match p with
  | .one a => a
  | .switchOn axis cut small large =>
    if (match axis with | .rows => r | .cols => n | .depth => k) < cut then small else large

def tilesOK (t u : Nat) :=
  decide (1 ≤ u ∧ u ≤ 16 ∧ u ≤ t ∧ t ≤ 256 ∧ t % u = 0)

def panelSteps : List Edit := [.tile 64 32,.panel,.registers 16,.vector]

def panel (s : Numeric.Spec) : Numeric.Plan :=
  { base s with block:=64, chunk:=32, width:=16, simd:=true,pack:=true }

def metricOK (s : Numeric.Spec) :=
  s.valid && s.mode != .binary32 && s.outer == [0] && s.x == 1 && s.sums == [] && s.k == 2

def Spec.valid : Spec → Bool
  | .graph g => g.valid
  | .metric s => metricOK s

def legalArm : Spec → Arm → Bool
  | _, .plain => true
  | .graph _, .rows _ _ t u _ => tilesOK t u
  | .metric s, .panel => chain s (base s) panelSteps
  | .metric s, .depth t u _ => tilesOK t u && unit s.k s.a && unit s.k s.b
  | _, _ => false

def admissible (s : Spec) : Plan → Bool
  | .one a => legalArm s a
  | .switchOn _ cut small large =>
    decide (0 < cut ∧ cut ≤ 65536) && legalArm s small && legalArm s large

theorem branch (s : Spec) (p : Plan) (ok : admissible s p) (r n k : Nat) :
    legalArm s (choose p r n k) := by
  cases p with
  | one => exact ok
  | switchOn axis cut a b =>
    simp only [admissible,Bool.and_eq_true] at ok
    cases axis <;> simp only [choose] <;> split <;> first | exact ok.1.2 | exact ok.2

def columns (a : Arm) (n : Nat) :=
  (bands a.tiles.1 (List.range n)).flatMap fun block =>
    (bands a.tiles.2 block).flatMap id

theorem twoLevels (a : Arm) (n : Nat) : columns a n = List.range n := by
  have plain (xs : List Nat) : xs.flatMap (fun i => [i]) = xs := by
    induction xs <;> simp_all
  have split (w : Nat) (xs : List Nat) : (bands w xs).flatMap id = xs := by
    simpa only [plain] using flattenBands w xs (fun i => [i])
  simp only [columns,split]
  apply split

def halves (p : Bool) (r : Nat) :=
  let cut := if p then r/2 else r
  ((List.range r).take cut,(List.range r).drop cut)

theorem partition (p : Bool) (r : Nat) :
    (halves p r).1 ++ (halves p r).2 = List.range r ∧
    (∀ x ∈ (halves p r).1, x ∉ (halves p r).2) := by
  have eq : (halves p r).1 ++ (halves p r).2 = List.range r := by
    simp only [halves,List.take_append_drop]
  have h : ((halves p r).1 ++ (halves p r).2).Nodup := by rw [eq]; exact List.nodup_range
  exact ⟨eq,fun x hx hy => (List.pairwise_append.mp h).2.2 x hx x hy rfl⟩

theorem addresses (a : Arm) (r n : Nat) :
    let workers := halves a.parallel r
    ((workers.1 ++ workers.2).flatMap fun i => (columns a n).map (fun j => n*i+j)) =
    List.range (r*n) := by
  simp only [(partition a.parallel r).1,twoLevels,rangeBlocks]

/-- Two eight-lane widening sums and scalar cleanup are a partition
    of the original reductions. Prefix bounds also bound every subgroup. -/
def horizontal (xs : List Pair) (f : Pair → Nat) :=
  total (bands 16 xs) fun lane => total (bands 8 lane) (fun ys => total ys f)

theorem depthOrder (xs : List Pair) (f : Pair → Nat) : horizontal xs f = total xs f := by
  have plain (ys : List Pair) : ys.flatMap (fun i => [i]) = ys := by
    induction ys <;> simp_all
  have sum (w : Nat) (ys : List Pair) :
      total (bands w ys) (fun zs => total zs f) = total ys f := by
    have same : (bands w ys).flatMap id = ys := by
      simpa only [plain] using flattenBands w ys (fun i => [i])
    simpa only [totalFlat, id_eq] using congrArg (fun z => total z f) same
  simp only [horizontal, sum]

def metricPlan (s : Numeric.Spec) (a : Arm) :=
  if a == .panel then panel s else base s

theorem contiguousReduction (s : Numeric.Spec) (t u : Nat) (parallel : Bool)
    (ok : legalArm (.metric s) (.depth t u parallel)) (d strides p : Point) (j : Nat) :
    let next := Grid.set p s.k (p s.k+j)
    address d strides next s.a = address d strides p s.a + j ∧
    address d strides next s.b = address d strides p s.b + j := by
  have seq (us : List Use) (h : unit s.k us) :
      address d strides (Grid.set p s.k (p s.k+j)) us = address d strides p us + j := by
    have lin : linear s.k us := by simp [linear,h]
    have no : broadcast s.k us = false := by
      simp only [unit,beq_iff_eq] at h
      simp [broadcast,h]
    simpa [no] using laneAddress us s.k j d strides p lin
  simp only [legalArm,Bool.and_eq_true] at ok
  exact ⟨seq _ ok.1.2,seq _ ok.2⟩

theorem depthBound (s : Numeric.Spec) (good : s.valid) (d strides p : Point)
    (fits : Fits s d strides) (a b : Bytes) :
    horizontal (reference s d strides p) (contribution s.mode a b) < 2^32 := by
  have h := noWrap s (base s) d strides p good (start s) fits a b
    (loads s (base s) d strides p) [] (List.append_nil _).symm
  rw [readTrace _ _ _ _ _ (start s)] at h
  rw [depthOrder]
  exact h

theorem planeBound (r n plane i j : Nat) (hr : i < r) (hn : j < n)
    (hp : plane < 6) (rows : r ≤ 512) (cols : n ≤ 512) :
    (plane*r+i)*n+j < 6*512*512 := by
  have a := Nat.mul_le_mul_right r hp
  rw [Nat.succ_mul] at a
  have b := Nat.mul_le_mul_right n (show plane*r+i+1 ≤ 6*512 by omega)
  rw [Nat.succ_mul] at b
  omega

theorem resultSlots (g : DAG) (good : g.valid) (m : Semantics) (n : Nat) (fused byCell : Bool)
    (i j : Nat) (src : i ∈ g.results) (x : j<n) (limit : n≤512) :
    i < ((group fused g.nodes).foldl (evaluate m n) (fun _ => []) j).length ∧
    slot byCell i j < 16384 := by
  simp only [DAG.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  have := good.2 i src
  have := good.1.2.1
  rw [refinement,allocation,List.length_nil,Nat.zero_add]
  exact ⟨by omega,(slots byCell i j i j (by omega) (by omega) (by omega) (by omega)).1⟩

def Safe (s : Spec) (a : Arm) : Prop :=
  legalArm s a ∧
  (∀ r n, let w := halves a.parallel r
    ((w.1 ++ w.2).flatMap fun i => (columns a n).map (fun j => n*i+j)) = List.range (r*n)) ∧
  match s with
  | .graph g =>
    (∀ i (h : i < g.nodes.length), validNode i g.nodes[i]) ∧
    (∀ m n row, (group a.fuse g.nodes).foldl (evaluate m n) row =
       g.nodes.foldl (stage m n) row)
  | .metric t =>
    Correct t (metricPlan t a) ∧
    (∀ xs f, horizontal xs f = total xs f)

theorem armSafe (s : Spec) (a : Arm) (good : s.valid) (ok : legalArm s a) : Safe s a := by
  refine ⟨ok,addresses a,?_⟩
  cases s with
  | graph g =>
    simp only [Spec.valid,DAG.valid,Bool.and_eq_true] at good
    exact ⟨fun i h => by simpa using prior 0 g.nodes good.1.1 i h,
           fun m n row => refinement m n row a.fuse _⟩
  | metric t =>
    have valid : t.valid := by
      simp only [Spec.valid,metricOK,Bool.and_eq_true] at good
      exact good.1.1.1.1.1
    refine ⟨?_,depthOrder⟩
    unfold metricPlan
    split
    · rename_i h
      have eq : a = .panel := by simpa using h
      subst a
      exact correct t valid panelSteps ok
    · exact correct t valid [] rfl

end CLean.Graph
