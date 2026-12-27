namespace CM
open Project

def DrainedMap (n : Nat) (s : State) (after : Tables) : Prop :=
  s.quiet ∧ (∀ i, Free n s i) ∧
  (∀ i, i < n → Drained (after i) ∧
    (after i).issued = (s.tables i).issued ∧ (after i).released = (s.tables i).issued) ∧
  (∀ log, Tear n s.tables after log →
    log.Nodup ∧ none ∈ log ∧ (∀ i, some i ∈ log ↔ i < n))

-- A valid open followed by any finite prefix. No bounds on the number of
-- callers, invocations, overlapping operations, resizes or allocation denials.
def MapGuarantee (n : Nat) : Prop :=
  ∀ es s, History n es s →
    Safe n s ∧ Linearizable (es.filterMap visible) (contents n s.tables) ∧
    (∀ a, es.filterMap (localEvent a) = (s.phase a).events a) ∧
    (∀ a op r t, Step n s (.point a op r) t →
      index n op < n ∧ s.phase a = .locked op ∧ t.phase a = .applied op r ∧
      (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
      (∀ i, i ≠ index n op → t.tables i = s.tables i)) ∧
    (¬ s.quiet → ∀ p : Permit, ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ b, Bounded s b → work s.phase b = work t.phase b + 1) ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op)))) ∧
    (∀ after, Close n s after → DrainedMap n s after) ∧
    ∃ suffix t after, History n (es ++ suffix) t ∧ (∀ e ∈ suffix, Event.internal e) ∧
      Linearizable ((es ++ suffix).filterMap visible) (contents n t.tables) ∧
      Close n t after ∧ DrainedMap n t after

def Certificate : Prop :=
  ∀ n alloc permit, let a := create n alloc permit
    (a.published = none ∧ a.freed = a.allocd ∧ a.unwound = a.initialized.reverse) ∨
    (a.published = some initial ∧ WidthOK n ∧ alloc = true ∧
      (∀ i, i < n → permit i = true) ∧ a.initialized = List.range n ∧
      a.unwound = [] ∧ a.allocd = true ∧ a.freed = false ∧ MapGuarantee n)

theorem drains {n : Nat} {s : State} {after : Tables} (h : Safe n s) (e : Close n s after) :
    DrainedMap n s after :=
  ⟨e.1,(close_locks e).1,(close_safe h e).2,fun _ run => released_once run⟩

theorem guarantee {n : Nat} (width : WidthOK n) : MapGuarantee n := by
  intro es s hist
  have h := safe hist
  refine ⟨h,linearizable hist,per_call hist,fun _ op _ _ step => ⟨routed width.1 op,owner hist step⟩,
    ?_,fun _ close => drains h close,?_⟩
  · intro active p
    obtain ⟨e,t,step,internal,permit⟩ := progress h active p
    exact ⟨e,t,step,internal,fun _ bound => (decreases bound step internal).2,permit⟩
  · obtain ⟨tail,t,last,quiet,inner⟩ := drain hist
    obtain ⟨after,close⟩ := can_close (safe last) quiet
    exact ⟨tail,t,after,last,inner,linearizable last,close,drains (safe last) close⟩

theorem verified : Certificate := by
  intro n alloc permit
  rcases startup_safe n alloc permit with ⟨openOK,width,yes,all,locks,u,a,f⟩|failed
  · exact .inr ⟨openOK,width,yes,all,locks,u,a,f,guarantee width⟩
  · exact .inl failed

end CM
