namespace CM
open Project

variable {n : Nat} {s t : State} {es : List Event}

-- A point in any prefix must be emitted by the sole owner of that shard.
-- This is proved from the step rules and reachable states.
theorem owner {a : Nat} {op : Op} {r : Reply} (hist : History n es s)
    (act : Step n s (.point a op r) t) :
    s.phase a = .locked op ∧ t.phase a = .applied op r ∧
    (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
    (∀ i, i ≠ index n op → t.tables i = s.tables i) := by
  cases act with
  | applyOp _ _ _ _ _ lock _ =>
    refine ⟨lock,by simp [set],?_,fun i ne => by simp [set,ne]⟩
    exact fun b held => (safe hist).unique _ b a held (by rw [lock]; exact rfl)

-- Even while other operations interleave, nothing can change a protected
-- table except the owner's own point. Includes the interval before release.
theorem protected_table {i a : Nat} {e : Event} (hist : History n es s)
    (held : Phase.holds n i (s.phase a)) (step : Step n s e t)
    (other : ∀ op r, e ≠ .point a op r) : t.tables i = s.tables i := by
  cases step with
  | applyOp b op p r o lock run =>
    have ne : i ≠ index n op := by
      intro eq
      have same := (safe hist).unique i b a (by rw [lock]; exact eq.symm) held
      exact other op r (by rw [same])
    simp [set,ne]
  | _ => rfl

private theorem swap {α : Type} (b : Nat → α) (i j : Nat) (x y : α) (ne : i ≠ j) :
    set (set b i x) j y = set (set b j y) i x := by
  funext k
  by_cases eq : k = i
  · simp [eq,set,ne]
  · simp [eq,set]

def commit (n : Nat) (s : State) (a : Nat) (op : Op) (r : Reply) (o : Obj) : State :=
  ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩

-- Once two distinct owners hold locks both orders can execute, even if
-- one or both extracted operations grow, fail allocation or roll back.
theorem commute {a b : Nat} {x y : Op} (hist : History n es s) (diff : a ≠ b)
    (ax : s.phase a = .locked x) (byy : s.phase b = .locked y) (p q : Permit) :
    index n x ≠ index n y ∧ ∃ r w u v z,
      Step n s (.point a x r) u ∧ Step n s (.point b y w) v ∧
      Step n u (.point b y w) z ∧ Step n v (.point a x r) z ∧
      Exec (s.tables (index n x)) x p r (u.tables (index n x)) ∧
      Exec (s.tables (index n y)) y q w (v.tables (index n y)) := by
  have h := safe hist
  have ne : index n x ≠ index n y := by
    intro eq
    exact diff (h.unique (index n x) a b (by rw [ax]; exact rfl) (by rw [byy]; exact eq.symm))
  have vx := h.valid a
  have vy := h.valid b
  rw [ax] at vx
  rw [byy] at vy
  obtain ⟨r,o,rx⟩ := exists_exec (h.good (index n x)) vx p
  obtain ⟨w,d,ry⟩ := exists_exec (h.good (index n y)) vy q
  let u := commit n s a x r o
  let v := commit n s b y w d
  have same : commit n u b y w d = commit n v a x r o := by
    simp only [u,v,commit]
    rw [swap _ _ _ _ _ ne,swap _ _ _ _ _ diff]
  refine ⟨ne,r,w,u,v,commit n u b y w d,.applyOp a x p r o ax rx,.applyOp b y q w d byy ry,?_,?_,?_,?_⟩
  · exact .applyOp b y q w d (by simp [u,commit,set,diff.symm,byy])
      (by simpa [u,commit,set,ne.symm] using ry)
  · rw [same]
    exact .applyOp a x p r o (by simp [v,commit,set,diff,ax])
      (by simpa [v,commit,set,ne] using rx)
  · simpa [u,commit,set] using rx
  · simpa [v,commit,set] using ry

-- Demonstrate actual overlap for any two operations routed to different
-- shards. This rules out a model that serializes all acquisitions globally.
theorem overlap (n : Nat) (x y : Op) (vx : x.valid) (vy : y.valid)
    (diff : index n x ≠ index n y) :
    ∃ s, History n [.invoke 0 x,.invoke 1 y,.silent,.silent] s ∧
      s.phase 0 = .locked x ∧ s.phase 1 = .locked y := by
  let s := (initial.move 0 (.waiting x)).move 1 (.waiting y)
  have h : History n [.invoke 0 x,.invoke 1 y] s :=
    .next (.next .start (.invoke 0 x rfl vx)) (.invoke 1 y rfl vy)
  have free : Free n s (index n x) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  have u := h.next (.acquire 0 x rfl free)
  have other : Free n (s.move 0 (.locked x)) (index n y) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  exact ⟨_,u.next (.acquire 1 y rfl other),rfl,rfl⟩

-- For an observed failed write, only allocation accounting can change.
theorem failed_point {id k v : Nat} (hist : History n es s)
    (step : Step n s (.point id (.put k v) (.put false)) t) :
    (k = 0 ∨ NeedsGrowth (s.tables (k % n)) k) ∧
    (t.tables (k % n) = s.tables (k % n) ∨ t.tables (k % n) = rollback (s.tables (k % n))) ∧
    (∀ j, j ≠ k % n → t.tables j = s.tables j) ∧ contents n t.tables = contents n s.tables := by
  have other := (owner hist step).2.2.2
  cases step with
  | applyOp _ _ p _ o lock run =>
    have h := safe hist
    have ok := h.valid id
    rw [lock] at ok
    obtain ⟨reason,unchanged⟩ := put_failure (h.good _) ok run
    refine ⟨reason.imp_right And.left,?_,other,?_⟩
    · simpa [set,index,Op.key] using unchanged
    · have eq : view o = view (s.tables (k % n)) := by
        have spec := (refines (op := .put k v) (h.good _) ok run).2
        generalize hv : view o = m at spec
        cases spec
        rfl
      funext x
      simp only [contents,set,index,Op.key]
      split
      next same => rw [eq,same]
      next => rfl

end CM
