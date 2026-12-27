import Std

namespace FJ

-- 48 is sizeof(Job) on the target ABI, checked by the launcher.
def hasJobs (n asked : Nat) (alloc : Bool) : Bool :=
  let w := width n asked
  decide (1 < w ∧ w - 1 ≤ 18446744073709551615 / 48) && alloc

-- Stop at the first denied creation. A bit after a failure cannot revive a launch.
def launches (permit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 =>
    let s := launches permit m
    if s = m ∧ permit m = true then m+1 else s

def plan (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) : Nat :=
  if hasJobs n asked alloc then launches permit (width n asked - 1) else 0

theorem safe_bytes {n asked : Nat} {alloc : Bool} (yes : hasJobs n asked alloc = true) :
    1 < width n asked ∧ 0 < (width n asked - 1) * 48 ∧
    (width n asked - 1) * 48 ≤ 18446744073709551615 ∧ alloc = true := by
  simp [hasJobs] at yes
  exact ⟨yes.1.1,by omega,by omega,yes.2⟩

theorem launches_spec (permit : Nat → Bool) (m : Nat) :
    launches permit m ≤ m ∧ (∀ j, j < launches permit m → permit j = true) ∧
    (launches permit m < m → permit (launches permit m) = false) := by
  induction m with
  | zero => simp [launches]
  | succ m ih =>
    obtain ⟨bound,earlier,failed⟩ := ih
    simp only [launches]
    split
    next yes =>
      refine ⟨Nat.le_refl _,?_,by omega⟩
      intro j hj
      by_cases eq : j = m
      · exact eq.symm ▸ yes.2
      exact earlier j (by omega)
    next no =>
      refine ⟨by omega,earlier,?_⟩
      intro _
      by_cases eq : launches permit m = m
      · rw [eq]
        exact Bool.eq_false_iff.mpr (fun ok => no ⟨eq,ok⟩)
      exact failed (by omega)

theorem plan_spec (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) :
    let s := plan n asked alloc permit
    let jobs := hasJobs n asked alloc
    s ≤ width n asked - 1 ∧ (jobs = false → s = 0) ∧
    (∀ j, j < s → permit j = true) ∧
    (jobs = true → s < width n asked - 1 → permit s = false) := by
  cases h : hasJobs n asked alloc with
  | false => simp [plan,h]
  | true => simpa [plan,h] using launches_spec permit (width n asked - 1)

theorem plan_lt {n : Nat} (asked : Nat) (alloc : Bool) (permit : Nat → Bool)
    (hn : 0 < n) : plan n asked alloc permit < width n asked := by
  have := (plan_spec n asked alloc permit).1
  have := width_pos asked hn
  omega

theorem plan_success {n asked : Nat} {alloc : Bool} {permit : Nat → Bool}
    (jobs : hasJobs n asked alloc = true)
    (all : ∀ j, j < width n asked - 1 → permit j = true) :
    plan n asked alloc permit = width n asked - 1 := by
  obtain ⟨le,_,_,failed⟩ := plan_spec n asked alloc permit
  apply Nat.le_antisymm le
  apply Nat.le_of_not_lt
  exact fun h => Bool.noConfusion ((failed jobs h).symm.trans (all _ h))

theorem plan_denied {n asked j : Nat} {alloc : Bool} {permit : Nat → Bool}
    (jobs : hasJobs n asked alloc = true) (valid : j < width n asked - 1)
    (earlier : ∀ i, i < j → permit i = true) (no : permit j = false) :
    plan n asked alloc permit = j := by
  obtain ⟨_,_,ok,failed⟩ := plan_spec n asked alloc permit
  rcases Nat.lt_trichotomy (plan n asked alloc permit) j with h|h|h
  · exact False.elim (Bool.noConfusion ((earlier _ h).symm.trans (failed jobs (by omega))))
  · exact h
  · exact False.elim (Bool.noConfusion ((ok j h).symm.trans no))

-- A done event represents the end of all memory accesses by that lane.
-- Lane s is the caller's suffix, a no-op for n = 0. The initial state has
-- metadata iff mem. Closing releases it iff it was acquired.
structure Pool where
  launched : Nat
  joined : Nat
  done : Nat → Bool
  closed : Bool

def Pool.initial : Pool := ⟨0,0,fun _ => false,false⟩

def Pool.finish (h : Pool) (j : Nat) : Pool :=
  {h with done := fun k => if k = j then true else h.done k}

def Pool.allocated (mem : Bool) (h : Pool) : Bool := mem && !h.closed

inductive Step (s : Nat) (mem : Bool) : Pool → Pool → Prop where
  | launch (h : Pool) (live : h.closed = false) (jobs : mem = true) (ready : h.launched < s) :
      Step s mem h {h with launched := h.launched+1}
  | complete (h : Pool) (j : Nat) (live : h.closed = false)
      (owned : j < h.launched ∨ (j = s ∧ h.launched = s)) (pending : h.done j = false) :
      Step s mem h (h.finish j)
  | join (h : Pool) (live : h.closed = false) (caller : h.done s = true)
      (handle : h.joined < h.launched) (finished : h.done h.joined = true) :
      Step s mem h {h with joined := h.joined + 1}
  | close (h : Pool) (live : h.closed = false) (caller : h.done s = true)
      (drained : h.joined = s) : Step s mem h {h with closed := true}

inductive Reach (s : Nat) (mem : Bool) : Pool → Prop where
  | start : Reach s mem Pool.initial
  | next {h t : Pool} : Reach s mem h → Step s mem h t → Reach s mem t

def Safe (s : Nat) (mem : Bool) (h : Pool) : Prop :=
  h.joined ≤ h.launched ∧ h.launched ≤ s ∧ (mem = false → h.launched = 0) ∧
  (∀ j, h.done j = true → j < h.launched ∨ (j = s ∧ h.launched = s)) ∧
  (∀ j, j < h.joined → h.done j = true) ∧
  (h.closed = true → h.joined = s ∧ h.done s = true)

theorem life_safe (s : Nat) (mem : Bool) (h : Pool) (r : Reach s mem h) : Safe s mem h := by
  induction r with
  | start => simp [Safe,Pool.initial]
  | @next h t old step ih =>
    obtain ⟨a,b,c,d,e,g⟩ := ih
    cases step with
    | launch live jobs ready =>
      refine ⟨Nat.le_trans a (Nat.le_succ _),ready,by simp [jobs],?_,e,by simp [live]⟩
      intro j done
      have := d j done
      exact Or.inl (by simp; omega)
    | complete j live owned pending =>
      refine ⟨a,b,c,?_,?_,by simp [Pool.finish,live]⟩
      · intro k done
        by_cases eq : k = j
        · subst k
          exact owned
        exact d k (by simpa [Pool.finish,eq] using done)
      · intro k earlier
        simp [Pool.finish,e k earlier]
    | join live caller handle finished =>
      refine ⟨handle,b,c,d,?_,by simp [live]⟩
      intro k prior
      change k < h.joined + 1 at prior
      by_cases eq : k = h.joined
      · subst k
        exact finished
      exact e k (by omega)
    | close live caller drained =>
      exact ⟨a,b,c,d,e,fun _ => ⟨drained,caller⟩⟩

theorem released {s : Nat} {mem : Bool} {h : Pool} (r : Reach s mem h) (closed : h.closed = true) :
    h.launched = s ∧ h.joined = s ∧ (∀ j, j ≤ s → h.done j = true) ∧
    h.allocated mem = false ∧ ∀ t, ¬ Step s mem h t := by
  obtain ⟨a,b,_,_,e,g⟩ := life_safe _ _ _ r
  obtain ⟨joined,caller⟩ := g closed
  refine ⟨by omega,joined,?_,by simp [Pool.allocated,closed],?_⟩
  · intro j hj
    by_cases eq : j = s
    · subst j
      exact caller
    exact e j (by omega)
  · intro t step
    cases step <;> simp_all

theorem closed {s : Nat} {mem : Bool} {h : Pool} (r : Reach s mem h) (halt : h.closed = true) :
    h.joined = s ∧ h.launched = s ∧ ∀ j, j ≤ s → h.done j = true := by
  obtain ⟨launched,joined,done,_⟩ := released r halt
  exact ⟨joined,launched,done⟩

-- If the caller waits for the next child, its completion is enabled. No
-- ordering constraint is placed on children that finish before this join.
theorem progress (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) (h : Pool)
    (r : Reach (plan n asked alloc permit) (hasJobs n asked alloc) h) (live : h.closed = false) :
    ∃ t, Step (plan n asked alloc permit) (hasJobs n asked alloc) h t := by
  let s := plan n asked alloc permit
  obtain ⟨joined,launched,_,_⟩ := life_safe _ _ _ r
  change h.launched ≤ s at launched
  by_cases more : h.launched < s
  · have allocOK : hasJobs n asked alloc = true := by
      by_cases yes : hasJobs n asked alloc = true
      · exact yes
      have no := Bool.eq_false_iff.mpr yes
      have eq : s = 0 := (plan_spec n asked alloc permit).2.1 no
      omega
    exact ⟨_,.launch h live allocOK more⟩
  have full : h.launched = s := by omega
  cases caller : h.done s with
  | false => exact ⟨_,.complete h s live (Or.inr ⟨rfl,full⟩) caller⟩
  | true =>
    by_cases next : h.joined < h.launched
    · cases done : h.done h.joined with
      | false => exact ⟨_,.complete h h.joined live (Or.inl next) done⟩
      | true => exact ⟨_,.join h live caller next done⟩
    · exact ⟨_,.close h live caller (by change h.joined = s; omega)⟩

-- Completion can occur in any order, including while other threads launch.
-- This witness chooses one serial order to show that closure is reachable.
theorem lifecycle (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) :
    ∃ h, Reach (plan n asked alloc permit) (hasJobs n asked alloc) h ∧ h.closed = true := by
  let s := plan n asked alloc permit
  let mem := hasJobs n asked alloc
  have enabled : mem = false → s = 0 := (plan_spec n asked alloc permit).2.1
  have spawn (k : Nat) (le : k ≤ s) :
      ∃ h, Reach s mem h ∧ h.launched = k ∧ h.joined = 0 ∧ h.closed = false ∧
        (∀ j, j < k → h.done j = true) := by
    induction k with
    | zero => exact ⟨Pool.initial,.start,rfl,rfl,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨h,r,l,j,live,done⟩ := ih (by omega)
      have jobs : mem = true := by cases hm : mem <;> simp_all <;> omega
      let t := {h with launched := h.launched + 1}
      have rt : Reach s mem t := .next r (.launch _ live jobs (by omega))
      have pending : t.done k = false := by
        have allowed := (life_safe _ _ _ r).2.2.2.1
        exact Bool.eq_false_iff.mpr (fun yes => by have := allowed k yes; omega)
      refine ⟨t.finish k,.next rt (.complete _ k live (Or.inl (by simp [t,l])) pending),
              by simp [Pool.finish,t,l],j,live,?_⟩
      intro x hx
      by_cases eq : x = k
      · simp [Pool.finish,eq]
      · simp [Pool.finish,t,eq,done x (by omega)]
  obtain ⟨h,r,l,j,live,done⟩ := spawn s (Nat.le_refl s)
  have caller : ∃ t, Reach s mem t ∧ t.launched = s ∧ t.joined = 0 ∧ t.closed = false ∧
      ∀ x, x ≤ s → t.done x = true := by
    cases state : h.done s with
    | true =>
      refine ⟨h,r,l,j,live,?_⟩
      intro x hx
      by_cases eq : x = s
      · subst x
        exact state
      exact done x (by omega)
    | false =>
      refine ⟨h.finish s,.next r (.complete _ _ live (Or.inr ⟨rfl,l⟩) state),l,j,live,?_⟩
      intro x hx
      by_cases eq : x = s
      · simp [Pool.finish,eq]
      · simp [Pool.finish,eq,done x (by omega)]
  obtain ⟨t,rt,lt,jt,livet,allDone⟩ := caller
  have join (k : Nat) (le : k ≤ s) : Reach s mem {t with joined := k} := by
    induction k with
    | zero => rw [← jt]; exact rt
    | succ k ih =>
      exact .next (ih (by omega)) (.join _ livet (allDone s (by omega))
        (by simp; omega) (allDone k (by omega)))
  exact ⟨_,.next (join s (Nat.le_refl _)) (.close _ livet (allDone s (Nat.le_refl _)) rfl),rfl⟩

end FJ
