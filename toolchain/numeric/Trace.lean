import Plan
namespace CLean.Numeric
open CLean.Grid

private theorem weave {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    have h : (xs.flatMap f ++ g x).Perm (g x ++ xs.flatMap f) := List.perm_append_comm
    simpa only [List.append_assoc] using (h.append_right (xs.flatMap g)).trans (by
      rw [List.append_assoc]
      exact List.Perm.append_left _ ih)

private theorem exchange {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
    (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append_left _ ih).trans (weave ys (f x) _)

private theorem more (d p : Point) (xs : List Nat) (a : Nat) :
    events d (xs ++ [a]) p =
      (events d xs p).flatMap (fun z => (List.range (d a)).flatMap
        fun i => [Grid.set z a i]) := by
  induction xs generalizing p with
  | nil => simp [events]
  | cons x xs ih => simp only [List.cons_append, events, ih, List.flatMap_assoc]

def visits (s : Spec) (q : Plan) (d : Point) :=
  (bands q.block (List.range (d s.x))).flatMap fun tile =>
    (events d q.outer (fun _ => 0)).flatMap fun p =>
      (bands q.width tile).flatMap fun group =>
        group.flatMap fun i => [Grid.set p s.x i]

theorem validAxes (s : Spec) (good : s.valid) : s.axes.Nodup := by
  simp only [Spec.valid,Bool.and_eq_true,beq_iff_eq] at good
  rw [good.1.1.1]
  exact List.nodup_range

theorem leftND {xs ys : List Nat} (nd : (xs ++ ys).Nodup) : xs.Nodup :=
  (List.pairwise_append.mp nd).1

theorem rightND {xs ys : List Nat} (nd : (xs ++ ys).Nodup) : ys.Nodup :=
  (List.pairwise_append.mp nd).2.1

theorem visitPerm (s : Spec) (q : Plan) (d : Point) (good : s.valid) (ok : legal s q) :
    (visits s q d).Perm (events d s.outputs (fun _ => 0)) := by
  have h := (layout s q ok).1
  have nd : s.outer.Nodup := leftND
    (leftND (validAxes s good))
  have rows := interchange d _ _ h (h.nodup_iff.mpr nd) (fun _ => 0)
  unfold visits
  rw [Spec.outputs, more]
  refine (exchange (bands q.block (List.range (d s.x))) (events d q.outer (fun _ => 0))
    (fun tile p => (bands q.width tile).flatMap fun group =>
      group.flatMap fun i => [Grid.set p s.x i])).trans ?_
  simp only [flattenBands]
  exact List.Perm.flatMap_right _ rows

theorem disjointWrites (s : Spec) (q : Plan) (d : Point) (good : s.valid) (ok : legal s q) :
    ((visits s q d).map (fun z => dense d z s.outputs)).Perm
      (List.range (volume d s.outputs)) := by
  have nd : s.outputs.Nodup := leftND (validAxes s good)
  rw [← destinations d (fun _ => 0) _ nd]
  exact (visitPerm s q d good ok).map _

/-- One buffer holds the current item. The next load is issued only when
    the list of remaining items is nonempty. The last buffer drains once. -/
def stream {α : Type} (cur : α) : List α → List α
  | [] => [cur]
  | next::rest => cur :: stream next rest

def issue {α : Type} (pipe : Bool) (xs : List α) :=
  match pipe,xs with
  | true, cur::rest => stream cur rest
  | _, _ => xs

theorem pipeline {α : Type} (pipe : Bool) (xs : List α) : issue pipe xs = xs := by
  cases pipe <;> cases xs <;> try rfl
  rename_i cur rest
  change stream cur rest = _
  induction rest generalizing cur with
  | nil => rfl
  | cons next rest ih => rw [stream, ih]

theorem lookahead (k stop n : Nat) (advance : k+1 < stop)
    (limit : stop ≤ n) (span : n < 2^30) :
    k < n ∧ k+1 < n ∧ k+1 < 2^64 := by omega

def points (s : Spec) (q : Plan) (d p : Point) :=
  (events d q.sums p).flatMap fun z =>
    (bands q.chunk (List.range (d s.k))).flatMap fun strip =>
      (issue q.pipe strip).flatMap fun i => [Grid.set z s.k i]

theorem reductionTrace (s : Spec) (q : Plan) (d p : Point) :
    points s q d p = events d (q.sums ++ [s.k]) p := by
  rw [more]
  simp only [points,pipeline,flattenBands]

def locations (s : Spec) (d strides z : Point) :=
  (address d strides z s.a, address d strides z s.b)

def loads (s : Spec) (q : Plan) (d strides p : Point) :=
  (points s q d p).map (fun z => (address d strides z s.a,
    address d strides (if q.pack then hide s z else z) s.b))

def reference (s : Spec) (d strides p : Point) :=
  (events d s.reductions p).map (locations s d strides)

theorem readTrace (s : Spec) (q : Plan) (d strides p : Point) (ok : legal s q) :
    loads s q d strides p =
    (events d (q.sums ++ [s.k]) p).map (locations s d strides) := by
  rw [loads,reductionTrace]
  apply List.map_congr_left
  intro z _
  simp only [locations]
  by_cases h : q.pack
  · simp [h,hoist s q ok h d strides z]
  · simp [h]

theorem sources (s : Spec) (q : Plan) (d strides p : Point) (good : s.valid)
    (ok : legal s q) :
    (loads s q d strides p).Perm (reference s d strides p) ∧
    (s.mode = .binary32 → loads s q d strides p = reference s d strides p) := by
  have nd : s.reductions.Nodup := rightND (validAxes s good)
  have h := (layout s q ok).2.append_right [s.k]
  rw [readTrace _ _ _ _ _ ok, reference]
  exact ⟨(interchange d _ _ h (h.nodup_iff.mpr nd) p).map _,
    fun fp => by rw [ordered s q ok fp]; rfl⟩

end CLean.Numeric
