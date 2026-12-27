namespace LF.Life
open CL Project

-- One shard. IDs are fresh ghost allocation events, never machine addresses.
-- The first live generation is current. Its older links are the rest of live.
structure Gen where
  id : Nat
  cap : Nat

def current : List Gen → Nat
  | [] => 0
  | g :: _ => g.cap

def slots : List Gen → Nat
  | [] => 0
  | g :: tail => g.cap + slots tail

-- The header and each cell occupy exactly sixteen bytes on the target ABI.
def bytes (gs : List Gen) := 16 * (gs.length + slots gs)
def maxCap := (maxWord - 16) / 16
def guardCap := (maxCap - 1) / 2

theorem growth_safe {n : Nat} (allowed : n ≤ guardCap) :
    n * 2 ≤ maxWord ∧ n * 2 + 1 ≤ maxWord ∧
    0 < nextSize n ∧ nextSize n ≤ maxCap ∧
    16 * nextSize n ≤ maxWord ∧ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord at *
  unfold nextSize
  split <;> omega

theorem guard_exact (n : Nat) :
    n ≤ guardCap ↔ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord nextSize
  split <;> omega

inductive Chain : List Gen → Prop
  | empty : Chain []
  | single {g} (positive : 0 < g.cap) (safe : g.cap ≤ maxCap) : Chain [g]
  | more {g h tail} (prior : Chain (h :: tail))
      (twice : g.cap = h.cap * 2 + 1) (safe : g.cap ≤ maxCap) : Chain (g :: h :: tail)

theorem geometric {gs} (chain : Chain gs) :
    gs = [] ∨ (0 < current gs ∧ current gs ≤ maxCap ∧
      slots gs < 2 * current gs ∧ bytes gs < 2 * (16 + 16 * current gs)) := by
  induction chain with
  | empty => exact .inl rfl
  | single pos safe =>
    right
    simp only [current,slots,bytes,List.length_cons,List.length_nil]
    omega
  | more prior twice safe ih =>
    right
    rcases ih with no|good
    · contradiction
    simp only [current,slots,bytes,List.length_cons] at good ⊢
    omega

theorem safe_blocks {gs} (chain : Chain gs) :
    ∀ g ∈ gs, 0 < g.cap ∧ 16 + 16 * g.cap ≤ maxWord := by
  suffices ∀ g ∈ gs, 0 < g.cap ∧ g.cap ≤ maxCap by
    intro g mem
    obtain ⟨pos,h⟩ := this g mem
    unfold maxCap maxWord at *
    omega
  induction chain with
  | empty => simp
  | single pos safe => simp [pos,safe]
  | more prior twice safe ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨by omega,safe⟩
    · exact ih g old

-- The activity count records outstanding calls in the model. It is not a
-- shared counter on the C read path. The owner supplies the quiet barrier.
structure State where
  issued : Nat
  live : List Gen
  freed : List Nat
  active : Nat
  closed : Bool

def start : State := ⟨0,[],[],0,false⟩
def publish (s : State) : State :=
  {s with issued := s.issued + 1, live := ⟨s.issued,nextSize (current s.live)⟩ :: s.live}
def attempt (s : State) (allocation : Bool) : State :=
  if current s.live ≤ guardCap ∧ allocation = true then publish s else s

def reclaim (s : State) : State :=
  {s with live := s.live.take 1, freed := (s.live.drop 1).map Gen.id ++ s.freed}
def destroy (s : State) : State :=
  {s with live := [], freed := s.live.map Gen.id ++ s.freed, closed := true}

-- Growth is committed at publication after initialization and copying.
-- A denied allocation or a write without growth changes no lifetime state.
inductive Step (s : State) : State → Prop
  | enter (open_ : s.closed = false) : Step s {s with active := s.active+1}
  | leave (busy : 0 < s.active) : Step s {s with active := s.active-1}
  | unchanged (open_ : s.closed = false) : Step s s
  | grow (open_ : s.closed = false) (guard : current s.live ≤ guardCap) :
      Step s (publish s)
  | collect (open_ : s.closed = false) (quiet : s.active = 0) : Step s (reclaim s)
  | close (open_ : s.closed = false) (quiet : s.active = 0) : Step s (destroy s)

inductive Reached : State → Prop
  | initial : Reached start
  | step {s t} (prior : Reached s) (action : Step s t) : Reached t

def Accounted (s : State) :=
  s.live.map Gen.id ++ s.freed = (List.range s.issued).reverse

variable {s t : State}

theorem attempt_step (open_ : s.closed = false) (allocation : Bool) :
    Step s (attempt s allocation) := by
  unfold attempt
  split
  · rename_i h
    exact .grow open_ h.1
  · exact .unchanged open_

theorem denied (s : State) (allocation : Bool)
    (refusal : guardCap < current s.live ∨ allocation = false) :
    attempt s allocation = s := by
  unfold attempt
  rw [if_neg]
  rintro ⟨h,yes⟩
  rcases refusal with overflow|no
  · omega
  · simp [no] at yes

theorem accounted (h : Reached s) : Accounted s := by
  induction h with
  | initial => rfl
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow =>
      simp only [Accounted,publish,List.range_succ,List.map_cons,List.cons_append,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at ih ⊢
      rw [ih]
    | collect =>
      unfold Accounted reclaim
      dsimp only
      rw [← List.append_assoc,← List.map_append,List.take_append_drop]
      exact ih
    | close => simpa [Accounted,destroy] using ih

theorem chain (h : Reached s) : Chain s.live := by
  induction h with
  | initial => exact .empty
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow _ guard =>
      obtain ⟨_,_,pos,safe,_⟩ := growth_safe guard
      simp only [publish]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .single pos safe
      | cons g rest =>
        have nz : g.cap ≠ 0 := by
          have bound := geometric ih
          simp only [current] at bound
          rcases bound with no|some
          · contradiction
          · exact Nat.ne_of_gt some.1
        exact .more ih (by simp [current,nextSize,nz]) safe
    | collect =>
      simp only [reclaim]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .empty
      | cons g rest =>
        rcases geometric ih with no | ⟨pos,safe,_⟩
        · contradiction
        · exact .single pos safe
    | close => exact .empty

theorem exact_id (h : Reached s) (id : Nat) :
    (s.live.map Gen.id).count id + s.freed.count id = if id < s.issued then 1 else 0 := by
  rw [← List.count_append,accounted h,List.count_reverse]
  by_cases allocated : id < s.issued
  · rw [if_pos allocated]
    have low := List.count_pos_iff.mpr (List.mem_range.mpr allocated)
    have high := List.nodup_iff_count.mp (List.nodup_range (n:=s.issued)) id
    omega
  · rw [if_neg allocated]
    exact List.count_eq_zero_of_not_mem (by simpa using allocated)

theorem balance (h : Reached s) : s.live.length + s.freed.length = s.issued := by
  simpa using congrArg List.length (accounted h)

theorem protected_step (a : Step s t) (busy : 0 < s.active) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  cases a with
  | enter | leave | unchanged => exact ⟨rfl,fun _ mem => mem⟩
  | grow => exact ⟨rfl,fun _ mem => List.mem_cons_of_mem _ mem⟩
  | collect _ quiet | close _ quiet => omega

-- Every intermediate state is busy, including the state before a reader's
-- final leave. The loop may contain any number of completed resizes.
inductive Busy : State → State → Prop
  | refl (s : State) : Busy s s
  | next {s t u} (span : Busy s t) (busy : 0 < t.active) (action : Step t u) : Busy s u

theorem retained (span : Busy s t) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  induction span with
  | refl => exact ⟨rfl,fun _ mem => mem⟩
  | next _ busy action ih =>
    obtain ⟨same,keep⟩ := protected_step action busy
    exact ⟨same.trans ih.1,fun g mem => keep g (ih.2 g mem)⟩

theorem collect_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (reclaim s) ∧ current (reclaim s).live = current s.live ∧
    (reclaim s).live = s.live.take 1 ∧
    (reclaim s).freed.length = s.live.length - 1 + s.freed.length ∧
    reclaim (reclaim s) = reclaim s := by
  refine ⟨.step h (.collect open_ quiet),?_,rfl,?_,?_⟩
  · simp only [reclaim]
    cases s.live <;> rfl
  · simp [reclaim]
  · simp only [reclaim]
    cases s.live <;> simp

theorem retired (h : Reached s) (closed : s.closed = true) :
    s.active = 0 ∧ s.live = [] ∧ ¬ ∃ t, Step s t := by
  have done : s.active = 0 ∧ s.live = [] := by
    induction h with
    | initial => contradiction
    | step _ action ih =>
      cases action with
      | leave busy =>
        have := (ih closed).1
        omega
      | close _ quiet => exact ⟨quiet,rfl⟩
      | enter o | unchanged o | grow o _ | collect o _ =>
        simp [publish,reclaim,o] at closed
  refine ⟨done.1,done.2,?_⟩
  rintro ⟨t,a⟩
  cases a with
  | leave busy => have := done.1; omega
  | enter o | unchanged o | grow o _ | collect o _ | close o _ => simp [o] at closed

theorem close_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (destroy s) ∧ (destroy s).live = [] ∧
    (destroy s).freed.length = s.issued ∧
    ∀ id < s.issued, (destroy s).freed.count id = 1 := by
  have final : Reached (destroy s) := .step h (.close open_ quiet)
  refine ⟨final,rfl,by simpa [destroy] using balance h,?_⟩
  intro id exists_
  simpa [destroy,exists_] using exact_id final id

end LF.Life
