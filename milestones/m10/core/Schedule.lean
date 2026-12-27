namespace FJ.Kernel

variable (k : Kernel)

-- The scheduler can expose a lane's result only after the worker has
-- processed every element. A worker can execute during a later launch.
inductive Event (mem : Bool) : Pool → k.World → Nat → Pool → k.World → Nat → Prop where
  | control {h t : Pool} {u : k.World} {r : Nat}
      (op : Step k.d.s mem h t)
      (ready : ∀ j, h.done j = false → t.done j = true → k.cursor (u.states j) = k.d.len j) :
      Event mem h u r t u r
  | work {h : Pool} {u : k.World} {r : Nat} (j f : Nat) (v : k.S)
      (openPool : h.closed = false)
      (launched : j < h.launched ∨ (j = k.d.s ∧ h.launched = k.d.s))
      (active : h.done j = false)
      (guard : k.guard (u.states j) = some true)
      (step : k.step f (u.states j) = some (v,none)) :
      Event mem h u r h (k.write u j v) (r+1)

inductive History (mem : Bool) : Pool → k.World → Nat → Prop where
  | start : History mem Pool.initial k.initial 0
  | next {h t u v r l} (before : History mem h u r) (one : k.Event mem h u r t v l) :
      History mem t v l

variable {mem : Bool} {h t : Pool} {u v : k.World} {r l : Nat}

theorem projects (hist : k.History mem h u r) :
    Reach k.d.s mem h ∧ k.Trace r u ∧
    ∀ j, h.done j = true → j ≤ k.d.s ∧ k.cursor (u.states j) = k.d.len j := by
  induction hist with
  | start => exact ⟨.start,.nil,by simp [Pool.initial]⟩
  | @next h t u v r l before event ih =>
    obtain ⟨pool,data,done⟩ := ih
    cases event with
    | control op ready =>
      have reach : Reach k.d.s mem t := .next pool op
      obtain ⟨_,le,_,ok,_⟩ := life_safe _ _ _ reach
      refine ⟨reach,data,?_⟩
      intro j flag
      cases hj : h.done j with
      | true => exact done j hj
      | false =>
        have := ok j flag
        exact ⟨by omega,ready j hj flag⟩
    | work j f state live launched active guard exec =>
      have bound := (life_safe _ _ _ pool).2.1
      have lane : j ≤ k.d.s := by omega
      refine ⟨pool,.next data (.run u j f state lane guard exec),?_⟩
      intro i flag
      have ne : i ≠ j := by
        intro eq
        subst i
        simp [active] at flag
      simpa [write,ne] using done i flag

theorem history_closed (hist : k.History mem h u r) (halt : h.closed = true) :
    k.complete u ∧ h.joined = k.d.s ∧ h.allocated mem = false := by
  obtain ⟨pool,_,done⟩ := k.projects hist
  obtain ⟨_,joined,allDone,freed,_⟩ := released pool halt
  exact ⟨fun j hj => (done j (allDone j hj)).2,joined,freed⟩

-- After either allocation or creation failure the caller is always
-- available for the remaining suffix. Existing children may finish first.
theorem history_progress (law : k.Laws) (jobs : mem = false → k.d.s = 0)
    (hist : k.History mem h u r) (live : h.closed = false) :
    ∃ t v l, k.Event mem h u r t v l := by
  obtain ⟨pool,data,done⟩ := k.projects hist
  obtain ⟨le,bound,_⟩ := life_safe _ _ _ pool
  by_cases more : h.launched < k.d.s
  · have yes : mem = true := by
      cases eq : mem with
      | false => have := jobs eq; omega
      | true => rfl
    exact ⟨_,_,_,.control (.launch h live yes more) (by intro i no yes; simp [no] at yes)⟩
  have full : h.launched = k.d.s := by omega
  obtain ⟨ok,fuel⟩ := k.invariants law data
  by_cases work : r < k.d.n
  · obtain ⟨_,tick⟩ := k.progress law data work
    cases tick with
    | run j f state hj guard exec =>
      have go : k.cursor (u.states j) < k.d.len j := by
        simpa [(law.control j _ hj (ok.2 j hj).1).2] using guard
      have active := Bool.eq_false_iff.mpr (fun flag => Nat.ne_of_lt go (done j flag).2)
      exact ⟨_,_,_,.work j f state live (by omega) active guard exec⟩
  have finished := (k.done_iff law data).mpr (by omega)
  have finish (j : Nat) (own : j < h.launched ∨ j = k.d.s ∧ h.launched = k.d.s)
      (todo : h.done j = false) : ∃ t v l, k.Event mem h u r t v l := by
    refine ⟨_,_,_,.control (.complete h j live own todo) ?_⟩
    intro i pending now
    have same : i = j := by
      by_cases eq : i = j
      · exact eq
      simp [Pool.finish,eq,pending] at now
    exact finished i (by omega)
  cases caller : h.done k.d.s with
  | false => exact finish k.d.s (Or.inr ⟨rfl,full⟩) caller
  | true =>
    by_cases waiting : h.joined < h.launched
    · cases next : h.done h.joined with
      | false => exact finish h.joined (Or.inl waiting) next
      | true => exact ⟨_,_,_,.control (.join h live caller waiting next) (by intro i no yes; simp [no] at yes)⟩
    · exact ⟨_,_,_,.control (.close h live caller (by omega)) (by intro i no yes; simp [no] at yes)⟩

private def tally (done : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally done n + if done n then 1 else 0

private theorem tally_le (done : Nat → Bool) (n : Nat) : tally done n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally]; split <;> omega

private theorem tally_inc (h : Pool) (j : Nat) (todo : h.done j = false) (n : Nat) :
    tally (h.finish j).done n = tally h.done n + if j < n then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih]
    by_cases eq : n = j
    · subst n
      simp [Pool.finish,todo]
    simp only [Pool.finish,if_neg eq]
    split <;> split <;> split <;> omega

-- Every abstract event spends exactly one unit of a bounded budget.
-- This does not bound real-world delays inside an OS operation.
def spent (h : Pool) (r : Nat) :=
  h.launched + h.joined + tally h.done (k.d.s+1) + r + if h.closed then 1 else 0

theorem event_cost (hist : k.History mem h u r) (event : k.Event mem h u r t v l) :
    k.spent t l = k.spent h r + 1 := by
  have bound := (life_safe _ _ _ (k.projects hist).1).2.1
  cases event with
  | work => simp [spent]; omega
  | control op ready =>
    cases op with
    | launch => simp [spent]; omega
    | join => simp [spent]; omega
    | close live => simp [spent,live]
    | complete j live own todo =>
      have inc := tally_inc h j todo (k.d.s+1)
      rw [if_pos (show j < k.d.s+1 by omega)] at inc
      simp only [spent,inc]
      simp [Pool.finish,live]
      omega

theorem event_bound (law : k.Laws) (hist : k.History mem h u r) :
    k.spent h r ≤ k.d.n + 3*k.d.s + 2 := by
  obtain ⟨pool,data,_⟩ := k.projects hist
  obtain ⟨a,b,_⟩ := life_safe _ _ _ pool
  have := (k.invariants law data).2
  have := tally_le h.done (k.d.s+1)
  unfold spent
  split <;> omega

theorem closable (law : k.Laws) (mem : Bool) (jobs : mem = false → k.d.s = 0) :
    ∃ h u, k.History mem h u k.d.n ∧ h.closed = true := by
  have build (m : Nat) : ∃ h u r, k.History mem h u r ∧ (h.closed = true ∨ m ≤ k.spent h r) := by
    induction m with
    | zero => exact ⟨_,_,_,.start,Or.inr (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨h,u,r,hist,ok⟩ := ih
      cases live : h.closed with
      | true => exact ⟨h,u,r,hist,Or.inl live⟩
      | false =>
        obtain ⟨t,v,l,event⟩ := k.history_progress law jobs hist live
        have cost := k.event_cost hist event
        simp [live] at ok
        exact ⟨t,v,l,.next hist event,Or.inr (by omega)⟩
  obtain ⟨h,u,r,hist,ok⟩ := build (k.d.n + 3*k.d.s + 3)
  have bound := k.event_bound law hist
  have halt : h.closed = true := ok.resolve_right (by omega)
  have ticks := (k.done_iff law (k.projects hist).2.1).mp (k.history_closed hist halt).1
  subst r
  exact ⟨h,u,hist,halt⟩

end FJ.Kernel

namespace FJ.Kernel

-- While the caller is joining children, later children may still be running.
-- The accumulator only uses the caller's completed result and the joined prefix.
theorem joined_total (k : Kernel) (law : k.Laws) {mem : Bool} {h : Pool} {u : k.World} {r : Nat}
    (hist : k.History mem h u r) (caller : h.done k.d.s = true) :
    k.total u h.joined = k.prefixSum k.d.n - k.prefixSum (k.d.lo k.d.s) +
      k.prefixSum (k.d.lo h.joined) ∧ k.total u h.joined ≤ k.d.n := by
  obtain ⟨reach,tr,finished⟩ := k.projects hist
  obtain ⟨a,b,_,_,used,_⟩ := life_safe _ _ _ reach
  have js := Nat.le_trans a b
  have inv := (k.invariants law tr).1
  let v := fun j => k.prefixSum (k.d.hi j) - k.prefixSum (k.d.lo j)
  have final (j : Nat) (done : h.done j = true) : k.result (u.states j) = v j := by
    obtain ⟨ok,atEnd⟩ := finished j done
    exact law.returned j _ ok (inv.2 _ ok).1 atEnd
  have eq (j : Nat) (le : j ≤ h.joined) : k.total u j = fold v k.d.s j := by
    induction j with
    | zero => exact final _ caller
    | succ j ih =>
      change k.total u j + k.result (u.states j) = fold v k.d.s j + v j
      rw [ih (by omega),final _ (used _ le)]
  rw [eq _ (Nat.le_refl _)]
  have each (j : Nat) (_ : j ≤ k.d.s) :
      v j = k.prefixSum (stop k.d.n k.d.w k.d.s j) - k.prefixSum (start k.d.n k.d.w j) := rfl
  exact ⟨fold_prefix law.base law.mono each js,
    (reduction k.d.width_ok k.d.spawned law.base law.mono law.bounded each).2 _ js⟩

-- Every active child has a unique outstanding handle backed by live job storage.
theorem live_child (k : Kernel) {mem : Bool} {h : Pool} {u : k.World} {r j : Nat}
    (hist : k.History mem h u r) (child : j < h.launched) (active : h.done j = false) :
    h.allocated mem = true ∧ h.joined ≤ j ∧ j < k.d.s := by
  have reach := (k.projects hist).1
  obtain ⟨_,b,no,_,used,_⟩ := life_safe _ _ _ reach
  have openPool : h.closed = false := by
    cases done : h.closed with
    | false => rfl
    | true =>
      have finished := (released reach done).2.2.1 j (by omega)
      simp [active] at finished
  have allocated : mem = true := by
    cases m : mem with
    | false => have := no m; omega
    | true => rfl
  refine ⟨by simp [Pool.allocated,allocated,openPool],?_,by omega⟩
  exact Nat.le_of_not_gt fun lt => Bool.noConfusion (active.symm.trans (used _ lt))

end FJ.Kernel

namespace FJ.Kernel
open CL

private theorem two_puts (b : Buf) (i j a c : Nat) (diff : i ≠ j) :
    (b.put i a).put j c = (b.put j c).put i a := by
  unfold Buf.put
  congr 1
  funext x
  by_cases same : x = i
  · simp [same,diff]
  · simp [same]

-- For any two enabled lanes, either order of the next two writes gives
-- exactly the same shared buffer and private states, including unfinished work.
theorem commute (k : Kernel) {u : k.World} {i j : Nat} (v w : k.S)
    (hi : i ≤ k.d.s) (hj : j ≤ k.d.s) (different : i ≠ j)
    (ai : k.cursor (u.states i) < k.d.len i) (aj : k.cursor (u.states j) < k.d.len j) :
    k.write (k.write u i v) j w = k.write (k.write u j w) i v := by
  have sep := exclusive k.d hi hj ai aj different
  simp only [write, if_neg different, if_neg (Ne.symm different)]
  congr 1
  · funext x
    by_cases same : x = i
    · simp [same,different]
    · simp [same]
  · exact two_puts _ _ _ _ _ sep

theorem diamond (k : Kernel) (law : k.Laws) {u : k.World} (ok : k.coherent u)
    {i j : Nat} (hi : i ≤ k.d.s) (hj : j ≤ k.d.s) (different : i ≠ j)
    (ai : k.cursor (u.states i) < k.d.len i) (aj : k.cursor (u.states j) < k.d.len j)
    (f g : Nat) :
    ∃ v w t, k.Tick u (k.write u i v) ∧ k.Tick u (k.write u j w) ∧
      t = k.write (k.write u i v) j w ∧ t = k.write (k.write u j w) i v ∧
      k.Tick (k.write u i v) t ∧ k.Tick (k.write u j w) t ∧
      k.step f (u.states i) = some (v,none) ∧ k.step g (u.states j) = some (w,none) := by
  obtain ⟨gi,v,vi⟩ := k.enabled law ok hi ai f
  obtain ⟨gj,w,wj⟩ := k.enabled law ok hj aj g
  have e := k.commute v w hi hj different ai aj
  refine ⟨v,w,_,.run _ i f v hi gi vi,.run _ j g w hj gj wj,rfl,e,?_,?_,vi,wj⟩
  · exact .run _ j g w hj (by simpa [write,Ne.symm different] using gj)
      (by simpa [write,Ne.symm different] using wj)
  · rw [e]
    exact .run _ i f v hi (by simpa [write,different] using gi)
      (by simpa [write,different] using vi)
end FJ.Kernel
