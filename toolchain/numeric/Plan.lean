import Domain
namespace CLean.Numeric
open CLean.Grid

structure Plan where
  outer : List Nat
  sums : List Nat
  block : Nat := 0
  chunk : Nat := 0
  width : Nat := 1
  simd : Bool := false
  pack : Bool := false
  pipe : Bool := false
  deriving DecidableEq, Repr

inductive Edit where
  | rows (permutation : List Nat)
  | reduce (permutation : List Nat)
  | tile (cols depth : Nat)
  | registers (width : Nat)
  | vector | panel | pipeline
  deriving Repr

def base (s : Spec) : Plan := { outer := s.outer, sums := s.sums }

def change (p : Plan) : Edit → Plan
  | .rows xs => {p with outer := xs}
  | .reduce xs => {p with sums := xs}
  | .tile n k => {p with block := n, chunk := k}
  | .registers w => {p with width := w}
  | .vector => {p with simd := true}
  | .panel => {p with pack := true}
  | .pipeline => {p with pipe := true}

def lanes (s : Spec) := if s.mode == .binary32 then 4 else 8

def mentions (x : Nat) (us : List Use) := us.filter (fun u => u.axis == x)
def broadcast (x : Nat) (us : List Use) := mentions x us == []
def unit (x : Nat) (us : List Use) := mentions x us == [⟨x,0,false⟩]
def linear (x : Nat) (us : List Use) := broadcast x us || unit x us

/-- Read-only input regions are disjoint from the dense result. A shared
    panel cannot address any index bound inside its producer's scope.
    A noncommutative accumulator must retain the order of all reductions. -/
def independent (s : Spec) := s.b.all (fun t => !s.outer.contains t.axis)

def extentOK (q : Plan) :=
  decide (1 ≤ q.width ∧ q.width ≤ 16 ∧ q.block ≤ 256 ∧ q.chunk ≤ 128 ∧
    q.block*q.chunk ≤ 4096 ∧ q.block % q.width = 0 ∧
    (q.block = 0 ↔ q.chunk = 0))

def axesOK (s : Spec) (q : Plan) := decide (q.outer.Perm s.outer ∧ q.sums.Perm s.sums)
def orderOK (s : Spec) (q : Plan) := s.mode != .binary32 || q.sums == s.sums
def packOK (s : Spec) (q : Plan) := !q.pack || (q.block != 0 && independent s)
def vectorOK (s : Spec) (q : Plan) :=
  !q.simd || (q.width % lanes s == 0 && linear s.x s.a && (q.pack || linear s.x s.b))

def legal (s : Spec) (q : Plan) :=
  axesOK s q && orderOK s q && packOK s q && extentOK q && vectorOK s q

def chain (s : Spec) (p : Plan) : List Edit → Bool
  | [] => true
  | e::es => legal s (change p e) && chain s (change p e) es

theorem start (s : Spec) : legal s (base s) := by
  simp [legal,axesOK,orderOK,packOK,extentOK,vectorOK,base]

theorem checked (s : Spec) (p : Plan) (es : List Edit) (h : legal s p)
    (each : chain s p es) : legal s (es.foldl change p) := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih =>
    simp only [chain, Bool.and_eq_true] at each
    exact ih _ each.1 each.2

theorem layout (s : Spec) (q : Plan) (h : legal s q) :
    q.outer.Perm s.outer ∧ q.sums.Perm s.sums := by
  simp only [legal, axesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem ordered (s : Spec) (q : Plan) (h : legal s q) (fp : s.mode = .binary32) :
    q.sums = s.sums := by
  simp only [legal,orderOK,fp,bne_self_eq_false,Bool.false_or,beq_iff_eq,Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- Remove indices unavailable at the point where the panel is filled. -/
def hide (s : Spec) (p : Point) := fun i => if i ∈ s.outer then 0 else p i

theorem hoist (s : Spec) (q : Plan) (ok : legal s q) (pack : q.pack)
    (d strides p : Point) :
    address d strides (hide s p) s.b = address d strides p s.b := by
  simp only [legal,packOK,pack,independent,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ok
  have good : ∀ u ∈ s.b, u.axis ∉ s.outer := by simpa using ok.1.1.2.2
  generalize s.b = us at good ⊢
  induction us with
  | nil => rfl
  | cons u us ih =>
    have outside := good u (by simp)
    rw [address,address,ih (fun t ht => good t (List.mem_cons_of_mem _ ht))]
    simp [Use.pos,hide,outside]

theorem panelIndex (q : Plan) (ok : extentOK q) (k x : Nat)
    (hk : k < q.chunk) (hx : x < q.block) : k*q.block+x < q.chunk*q.block ∧
      q.chunk*q.block ≤ 4096 := by
  have h := Nat.mul_le_mul_right q.block (show k+1 ≤ q.chunk by omega)
  rw [Nat.succ_mul] at h
  simp only [extentOK,decide_eq_true_eq] at ok
  rw [Nat.mul_comm q.block q.chunk] at ok
  omega

private theorem noLane (us : List Use) (x i : Nat) (d strides p : Point)
    (absent : mentions x us = []) :
    address d strides (Grid.set p x i) us = address d strides p us := by
  induction us with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.axis = x
    · simp [mentions,h] at absent
    · simp [mentions,h] at absent
      rw [address,address,ih (by simpa [mentions] using absent)]
      simp [Use.pos,Grid.set,h]

private theorem consecutive (us : List Use) (x j : Nat) (d strides p : Point)
    (one : mentions x us = [⟨x,0,false⟩]) :
    address d strides (Grid.set p x (p x+j)) us = address d strides p us + j := by
  induction us with
  | nil => contradiction
  | cons t ts ih =>
    by_cases h : t.axis = x
    · simp only [mentions,List.filter_cons,h,beq_self_eq_true,↓reduceIte,List.cons.injEq] at one
      rw [address,address,noLane ts _ _ _ _ _ one.2,one.1]
      simp [Use.pos,Use.scale,Grid.set]; omega
    · have rest : mentions x ts = [⟨x,0,false⟩] := by simpa [mentions,h] using one
      rw [address,address,ih rest]
      simp [Use.pos,Grid.set,h,Nat.add_assoc]

theorem laneAddress (us : List Use) (x j : Nat) (d strides p : Point)
    (valid : linear x us) :
    address d strides (Grid.set p x (p x+j)) us =
      address d strides p us + (if broadcast x us then 0 else j) := by
  unfold linear at valid
  split
  · rename_i h
    simp only [broadcast,beq_iff_eq] at h
    rw [noLane _ _ _ _ _ _ h, Nat.add_zero]
  · rename_i h
    simp only [h,Bool.false_or,unit,beq_iff_eq] at valid
    exact consecutive _ _ _ _ _ _ valid

end CLean.Numeric
