namespace CM
open Project

variable {n : Nat} {s t : State} {e : Event} {es : List Event}

def Event.internal : Event → Prop
  | .invoke _ _ => False
  | _ => True

theorem progress (h : Safe n s) (busy : ¬ s.quiet) (p : Permit) :
    ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op))) := by
  by_cases any : ∃ i a, Phase.holds n i (s.phase a)
  · obtain ⟨i,a,held⟩ := any
    have valid := h.valid a
    cases eq : s.phase a with
    | locked op =>
      rw [eq] at valid
      obtain ⟨r,o,run⟩ := exists_exec (h.good (index n op)) valid p
      refine ⟨_,_,.applyOp a op p r o eq run,True.intro,?_⟩
      intro j x y same
      cases same
      simpa [set] using run
    | applied op r => exact ⟨_,_,.unlock a op r eq,True.intro,by intros; contradiction⟩
    | _ => simp [eq,Phase.holds] at held
  · obtain ⟨a,active⟩ := Classical.not_forall.mp busy
    cases eq : s.phase a with
    | waiting op => exact ⟨_,_,.acquire a op eq (fun b held => any ⟨_,b,held⟩),True.intro,by intros; contradiction⟩
    | ready op r => exact ⟨_,_,.respond a op r eq,True.intro,by intros; contradiction⟩
    | locked op => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | applied op r => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | _ => simp [eq,Phase.inactive] at active

-- Four remaining transitions after invoking a call. Bound depends on the
-- finite support of call IDs, not on the size of the key or worker domains.
def Phase.cost : Phase → Nat
  | .waiting _ => 4
  | .locked _ => 3
  | .applied _ _ => 2
  | .ready _ _ => 1
  | _ => 0

def work (q : Nat → Phase) : Nat → Nat
  | 0 => 0
  | b+1 => work q b + (q b).cost

def Bounded (s : State) (b : Nat) := ∀ i, b ≤ i → s.phase i = .idle

theorem finite_ids (hist : History n es s) : ∃ b, Bounded s b := by
  induction hist with
  | start => exact ⟨0,fun _ _ => rfl⟩
  | next _ step ih =>
    obtain ⟨b,support⟩ := ih
    cases step with
    | invoke a | acquire a | applyOp a | unlock a | respond a =>
      refine ⟨max b (a+1),fun i hi => ?_⟩
      simpa [State.move,set,show i ≠ a by omega] using support i (by omega)

private theorem one_less (q : Nat → Phase) (a : Nat) (p : Phase)
    (less : (q a).cost = p.cost + 1) (b : Nat) :
    work q b = work (set q a p) b + if a < b then 1 else 0 := by
  induction b with
  | zero => simp [work]
  | succ b ih =>
    rw [work,work,ih]
    by_cases eq : b = a
    · subst b
      simp [set,less,Nat.add_assoc]
    · simp only [set, if_neg eq]
      split <;> split <;> omega

theorem decreases {b : Nat} (bound : Bounded s b) (step : Step n s e t) (internal : e.internal) :
    Bounded t b ∧ work s.phase b = work t.phase b + 1 := by
  have update (a : Nat) (p : Phase) (less : (s.phase a).cost = p.cost + 1) :
      (∀ i, b ≤ i → set s.phase a p i = .idle) ∧
      work s.phase b = work (set s.phase a p) b + 1 := by
    have small : a < b := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [bound a ge] at less
      simp [Phase.cost] at less
    exact ⟨fun i hi => by simp [set,show i ≠ a by omega,bound i hi],
      by simpa [small] using one_less _ _ _ less b⟩
  cases step with
  | invoke => exact False.elim internal
  | acquire a op wait _ => exact update a (.locked op) (by rw [wait]; rfl)
  | applyOp a op _ r _ lock _ => exact update a (.applied op r) (by rw [lock]; rfl)
  | unlock a op r done => exact update a (.ready op r) (by rw [done]; rfl)
  | respond a op r ready => exact update a (.returned op r) (by rw [ready]; rfl)

-- Once admissions stop, all pending operations can finish. A suffix contains
-- no new invocations. Arbitrarily many new calls are allowed before that.
theorem drain_bound {b k : Nat} (hist : History n es s) (bound : Bounded s b)
    (fuel : work s.phase b ≤ k) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧
      (∀ e ∈ suffix, Event.internal e) ∧ suffix.length ≤ k := by
  induction k generalizing es s with
  | zero =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨_,_,step,i,_⟩ := progress (safe hist) quiet (fun _ => false)
    have := (decreases bound step i).2
    omega
  | succ k ih =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨e,t,step,i,_⟩ := progress (safe hist) quiet (fun _ => true)
    obtain ⟨support,cost⟩ := decreases bound step i
    obtain ⟨tail,u,last,done,inner,len⟩ := ih (hist.next step) support (by omega)
    refine ⟨e::tail,u,by simpa using last,done,?_,by simp [len]⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq.symm ▸ i
    · exact inner x mem

theorem drain (hist : History n es s) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧ (∀ e ∈ suffix, Event.internal e) := by
  obtain ⟨b,h⟩ := finite_ids hist
  obtain ⟨suffix,t,hist',quiet,all,_⟩ := drain_bound hist h (Nat.le_refl _)
  exact ⟨suffix,t,hist',quiet,all⟩
end CM
