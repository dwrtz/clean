-- A data-plane schedule allows each active lane to take one loop iteration.
-- It overapproximates overlap by allowing even the last lane to run immediately.
-- Different lanes have disjoint mutable footprints, including at substep granularity.
namespace FJ
open CL

structure Layout where
  n : Nat
  w : Nat
  s : Nat
  width_ok : w ≤ n
  spawned : s < w

def Layout.lo (d : Layout) (j : Nat) := start d.n d.w j
def Layout.hi (d : Layout) (j : Nat) := stop d.n d.w d.s j
def Layout.len (d : Layout) (j : Nat) := d.hi j - d.lo j
def Layout.atIndex (d : Layout) (j i : Nat) := d.lo j + i

theorem Layout.range (d : Layout) {j : Nat} (hj : j ≤ d.s) :
    d.lo j < d.hi j ∧ d.hi j ≤ d.n := bounds d.width_ok d.spawned hj

theorem Layout.inside (d : Layout) {j i : Nat} (hj : j ≤ d.s) (hi : i < d.len j) :
    owns d.n d.w d.s j (d.atIndex j i) ∧ d.atIndex j i < d.n := by
  obtain ⟨lo,up⟩ := d.range hj
  change i < d.hi j - d.lo j at hi
  change (j ≤ d.s ∧ d.lo j ≤ d.lo j + i ∧ d.lo j + i < d.hi j) ∧ d.lo j + i < d.n
  omega

-- A word read or written by one lane cannot be in another lane's destination.
theorem exclusive (d : Layout) {j k i l : Nat} (hj : j ≤ d.s) (hk : k ≤ d.s)
    (hi : i < d.len j) (hl : l < d.len k) (different : j ≠ k) :
    d.atIndex j i ≠ d.atIndex k l := by
  intro eq
  have same := (d.inside hj hi).1
  rw [eq] at same
  exact different (owner_unique d.width_ok d.spawned same (d.inside hk hl).1)

-- The supplied guard and step are the expressions extracted from the worker.
structure Kernel where
  S : Type
  d : Layout
  dst : Buf
  seed : Nat → S
  cursor : S → Nat
  out : S → Buf
  result : S → Nat
  guard : CL.Expr S Bool
  step : CL.Cmd S Nat
  inv : Nat → S → Prop
  value : Nat → Nat
  prefixSum : Nat → Nat

namespace Kernel
variable (k : Kernel)

structure Laws : Prop where
  size : k.dst.size = k.d.n
  initial : ∀ j, j ≤ k.d.s → k.inv j (k.seed j) ∧ k.cursor (k.seed j) = 0
  control : ∀ j u, j ≤ k.d.s → k.inv j u →
    k.cursor u ≤ k.d.len j ∧ k.guard u = some (decide (k.cursor u < k.d.len j))
  advance : ∀ j u, j ≤ k.d.s → k.inv j u → k.cursor u < k.d.len j → ∀ f,
    ∃ v, k.step f u = some (v,none) ∧ k.inv j v ∧ k.cursor v = k.cursor u + 1 ∧
      (k.out v).data (k.cursor u) = k.value (k.d.atIndex j (k.cursor u))
  returned : ∀ j u, j ≤ k.d.s → k.inv j u → k.cursor u = k.d.len j →
    k.result u = k.prefixSum (k.d.hi j) - k.prefixSum (k.d.lo j)
  base : k.prefixSum 0 = 0
  mono : ∀ i j, i ≤ j → k.prefixSum i ≤ k.prefixSum j
  bounded : ∀ i, k.prefixSum i ≤ i

structure World where
  states : Nat → k.S
  memory : Buf

def initial : k.World := ⟨k.seed,k.dst⟩
def write (u : k.World) (j : Nat) (v : k.S) : k.World :=
  let i := k.cursor (u.states j)
  ⟨fun l => if l = j then v else u.states l,
    u.memory.put (k.d.atIndex j i) ((k.out v).data i)⟩

inductive Tick : k.World → k.World → Prop where
  | run (u : k.World) (j f : Nat) (v : k.S) (lane : j ≤ k.d.s)
      (enabled : k.guard (u.states j) = some true)
      (exec : k.step f (u.states j) = some (v,none)) : Tick u (k.write u j v)

inductive Trace : Nat → k.World → Prop where
  | nil : Trace 0 k.initial
  | next {r u v} (before : Trace r u) (one : k.Tick u v) : Trace (r+1) v

def coherent (u : k.World) : Prop :=
  u.memory.size = k.d.n ∧ ∀ j, j ≤ k.d.s →
    k.inv j (u.states j) ∧ ∀ i, i < k.cursor (u.states j) →
      u.memory.data (k.d.atIndex j i) = k.value (k.d.atIndex j i)

def complete (u : k.World) : Prop := ∀ j, j ≤ k.d.s → k.cursor (u.states j) = k.d.len j

def remaining (u : k.World) : Nat :=
  fold (fun j => k.d.len j - k.cursor (u.states j)) k.d.s k.d.s

private theorem fewer {s j : Nat} (hj : j ≤ s) (before after : Nat → Nat)
    (diff : before j = after j + 1) (same : ∀ i, i ≠ j → before i = after i) :
    fold before s s = fold after s s + 1 := by
  have h (r : Nat) (hr : r ≤ s) : fold before s r =
      fold after s r + (if j = s ∨ j < r then 1 else 0) := by
    induction r with
    | zero =>
      by_cases eq : s = j
      · subst j; simpa [fold] using diff
      · simp [fold,same s eq, Ne.symm eq]
    | succ r ih =>
      rw [fold,fold,ih (by omega)]
      by_cases eq : r = j
      · subst r; split <;> split <;> omega
      · rw [same r eq]; split <;> split <;> omega
  simpa [show j = s ∨ j < s by omega] using h s (Nat.le_refl _)

theorem initial_ok (law : k.Laws) : k.coherent k.initial ∧ k.remaining k.initial = k.d.n := by
  constructor
  · refine ⟨law.size,fun j hj => ⟨(law.initial j hj).1,?_⟩⟩
    simp [initial,(law.initial j hj).2]
  · apply (reduction (P := fun i => i) k.d.width_ok k.d.spawned rfl
      (fun _ _ h => h) (fun i => Nat.le_refl i) _).1
    intro j hj
    simp [initial,(law.initial j hj).2,Layout.len,Layout.lo,Layout.hi]

theorem enabled (law : k.Laws) {u : k.World} (ok : k.coherent u)
    {j : Nat} (hj : j ≤ k.d.s) (active : k.cursor (u.states j) < k.d.len j) (f : Nat) :
    k.guard (u.states j) = some true ∧ ∃ v, k.step f (u.states j) = some (v,none) := by
  have inv := (ok.2 j hj).1
  obtain ⟨v,exec,_⟩ := law.advance j _ hj inv active f
  exact ⟨by simp [(law.control j _ hj inv).2,active], v,exec⟩

theorem preservation (law : k.Laws) {u v : k.World} (ok : k.coherent u) (t : k.Tick u v) :
    k.coherent v ∧ k.remaining u = k.remaining v + 1 := by
  cases t with
  | run j f v hj test exec =>
    have inv := (ok.2 j hj).1
    have active : k.cursor (u.states j) < k.d.len j := by
      simpa [(law.control j _ hj inv).2] using test
    obtain ⟨v',run,good,inc,cell⟩ := law.advance j _ hj inv active f
    rw [exec] at run
    cases run
    constructor
    · refine ⟨ok.1,?_⟩
      intro l hl
      by_cases eq : l = j
      · subst l
        simp only [write,if_true]
        refine ⟨good,?_⟩
        intro i hi
        by_cases last : i = k.cursor (u.states j)
        · simp [last,cell]
        rw [Buf.put_other _ _ _ _ (by simp [Layout.atIndex,last])]
        exact (ok.2 j hj).2 i (by omega)
      · simp only [write, if_neg eq]
        refine ⟨(ok.2 l hl).1,?_⟩
        intro i hi
        have le := (law.control l _ hl (ok.2 l hl).1).1
        rw [Buf.put_other _ _ _ _ (exclusive k.d hl hj (Nat.lt_of_lt_of_le hi le) active eq)]
        exact (ok.2 l hl).2 i hi
    · apply fewer hj
      · simp only [write,if_true,inc]
        omega
      · intro i different
        simp [write,different]

theorem invariants (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) :
    k.coherent u ∧ k.remaining u + r = k.d.n := by
  induction tr with
  | nil => exact k.initial_ok law
  | next prev one ih =>
    obtain ⟨good,change⟩ := k.preservation law ih.1 one
    exact ⟨good,by rw [← ih.2,change]; omega⟩

private theorem fold_zero (a : Nat → Nat) (s : Nat) (i : Nat) :
    fold a s i = 0 ↔ a s = 0 ∧ ∀ j, j < i → a j = 0 := by
  induction i with
  | zero => simp [fold]
  | succ i ih =>
    rw [fold,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨⟨hs,pre⟩,last⟩
      refine ⟨hs,?_⟩
      intro j hj
      by_cases eq : j = i
      · rwa [eq]
      · exact pre j (by omega)
    · rintro ⟨hs,pre⟩
      exact ⟨⟨hs,fun j h => pre j (by omega)⟩,pre i (by omega)⟩

theorem done_iff (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) :
    k.complete u ↔ r = k.d.n := by
  obtain ⟨ok,cost⟩ := k.invariants law tr
  have zero : k.remaining u = 0 ↔ r = k.d.n := by omega
  rw [← zero, remaining, fold_zero]
  constructor
  · intro done
    exact ⟨by simp [done _ (Nat.le_refl _)],fun j hj => by simp [done j (Nat.le_of_lt hj)]⟩
  · rintro ⟨last,pre⟩ j hj
    have bound := (law.control j _ hj (ok.2 j hj).1).1
    by_cases eq : j = k.d.s
    · subst j; omega
    have := pre j (by omega)
    omega

-- An unfinished execution can always take another data step. Each such
-- step spends exactly one unit, regardless of which lane was chosen.
theorem progress (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u)
    (left : r < k.d.n) : ∃ v, k.Tick u v := by
  have ok := (k.invariants law tr).1
  have pending : ¬ k.complete u := fun h => Nat.ne_of_lt left ((k.done_iff law tr).mp h)
  unfold complete at pending
  obtain ⟨j,hj⟩ := Classical.not_forall.mp pending
  have inRange : j ≤ k.d.s := Classical.byContradiction (fun h => hj (fun le => False.elim (h le)))
  have bound := (law.control j _ inRange (ok.2 j inRange).1).1
  have ne : k.cursor (u.states j) ≠ k.d.len j := fun he => hj (fun _ => he)
  obtain ⟨guard,v,step⟩ := k.enabled law ok inRange (by omega) 0
  exact ⟨_,.run _ j 0 v inRange guard step⟩

theorem possible (law : k.Laws) : ∃ u, k.Trace k.d.n u := by
  have build (r : Nat) (h : r ≤ k.d.n) : ∃ u, k.Trace r u := by
    induction r with
    | zero => exact ⟨_,.nil⟩
    | succ r ih =>
      obtain ⟨u,tr⟩ := ih (by omega)
      obtain ⟨v,one⟩ := k.progress law tr h
      exact ⟨_,.next tr one⟩
  exact build _ (Nat.le_refl _)

def total (u : k.World) (m : Nat) := fold (fun j => k.result (u.states j)) k.d.s m

theorem correct (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) (done : k.complete u) :
    r = k.d.n ∧ u.memory.size = k.d.n ∧
    (∀ x, x < k.d.n → u.memory.data x = k.value x) ∧
    k.total u k.d.s = k.prefixSum k.d.n ∧ (∀ j, j ≤ k.d.s → k.total u j ≤ k.d.n) := by
  have ok := (k.invariants law tr).1
  refine ⟨(k.done_iff law tr).mp done,ok.1,?_,?_⟩
  · intro x hx
    obtain ⟨j,⟨hj,lo,hi⟩,_⟩ := coverage k.d.width_ok k.d.spawned hx
    change k.d.lo j ≤ x at lo
    change x < k.d.hi j at hi
    have lt : x - k.d.lo j < k.cursor (u.states j) := by
      rw [done _ hj,Layout.len]; omega
    simpa [Layout.atIndex,Nat.add_sub_of_le lo] using (ok.2 j hj).2 _ lt
  · exact reduction k.d.width_ok k.d.spawned law.base law.mono law.bounded
      (fun j hj => law.returned j _ hj (ok.2 j hj).1 (done j hj))

end Kernel
end FJ
