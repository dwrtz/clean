namespace LF.World
open CM Project CL

inductive Stage where
  | fresh
  | pending (start : Nat) (op : Op)
  | written (start commit : Nat) (k v : Nat) (r : Bool)
  | finished

abbrev Calls := Nat → Stage

-- A history contains only public calls and replies. In particular the
-- reader constructor supplies actual observations and their times, not
-- an assumed linearization point or a sequential map postcondition.
inductive History (w : World n) : Nat → Calls → List Event → Prop
  | empty : History w 0 (fun _ => .fresh) []
  | invoke {t calls log} (prior : History w t calls log) (a : Nat) (op : Op)
      (fresh : calls a = .fresh) (valid : op.valid) :
      History w t (CM.set calls a (.pending t op)) (log ++ [.invoke a op])
  | delay {t calls log} (prior : History w t calls log) (quiet : w.op t = none) :
      History w (t+1) calls log
  | commit {t calls log a k v start r} (prior : History w t calls log)
      (active : calls a = .pending start (.put k v))
      (written : w.op t = some (.put k v,.put r)) :
      History w (t+1) (CM.set calls a (.written start (t+1) k v r)) log
  | respond {t calls log a k v start point r} (prior : History w t calls log)
      (active : calls a = .written start point k v r) :
      History w t (CM.set calls a .finished) (log ++ [.reply a (.put r)])
  | read {t calls log a k old start root offset d r} (prior : History w t calls log)
      (active : calls a = .pending start (.get k old))
      (began : start ≤ root) (ordered : OrderedLoads offset)
      (loaded : w.read k old root offset = some (d,r))
      (within : root + offset d ≤ t) :
      History w t (CM.set calls a .finished) (log ++ [.reply a r])

def Matches (a : Nat) (es : List Tagged) : Stage → Prop
  | .fresh => es = []
  | .pending t op => es = [(t,.invoke a op)]
  | .written start pt k v r => es = [(start,.invoke a (.put k v)),(pt,.point a (.put k v) (.put r))]
  | .finished => ∃ t p q op r, es = [(t,.invoke a op),(p,.point a op r),(q,.reply a r)]

theorem legal {id : Nat} {es : List Tagged} {s : Stage} (ok : Matches id (localLog id es) s) :
    Legal id ((es.map Prod.snd).filterMap (localEvent id)) := by
  rw [local_projection]
  cases s with
  | fresh => unfold Matches at ok; rw [ok]; exact .absent
  | pending _ op => unfold Matches at ok; rw [ok]; exact .pending op
  | written _ _ _ _ _ => unfold Matches at ok; rw [ok]; exact .decided _ _
  | finished =>
    obtain ⟨t,p,q,op,r,e⟩ := ok
    rw [e]; exact .finished op r

variable {n : Nat} {w : World n} {t : Nat} {calls : Calls} {log : List Event}

theorem realize (hist : History w t calls log) :
    ∃ es, Play w t es ∧ publicLog es = log ∧
    ∀ id, Matches id (localLog id es) (calls id) := by
  induction hist with
  | empty => exact ⟨[],.start,rfl,fun _ => rfl⟩
  | @invoke t c l prior a op fresh valid ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.invoke a op)],play.snoc (.invoke a op) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [fresh] at base
        change localLog a es = [] at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @delay t c l prior quiet ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [quiet] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.silent)],play.snoc (.silent) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j; rw [local_append]; simpa [localLog,tag,localEvent] using f j
  | @commit t c l a k v start r prior active written ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [written] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.point a (.put k v) (.put r))],play.snoc (.point a (.put k v) (.put r)) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @respond t c l a k v start pt r prior active ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.reply a (.put r))],play.snoc (.reply a (.put r)) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,pt,t,.put k v,.put r,by simp [localLog,tag,localEvent]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @read t c l a k old start root offset d r prior active began order loaded within ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    obtain ⟨lo,hi,_,spec⟩ := w.read_point order loaded
    let cut := w.stamp (k%n) root (offset d)
    have base := f a
    rw [active] at base
    unfold Matches at base
    have early : ∀ e ∈ localLog a es, e.1 ≤ cut := by
      rw [base]
      simp only [List.mem_singleton]
      rintro e rfl
      exact Nat.le_trans began lo
    obtain ⟨ys,playing,visibleEq,focus⟩ := insert_read play (Nat.le_trans hi within) early spec
    refine ⟨ys ++ [(t,.reply a r)],playing.snoc (.reply a r) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,visibleEq,shown]; rfl
    · intro j
      rw [local_append,focus]
      by_cases eq : j = a
      · subst j
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,cut,t,.get k old,r,by simp [localLog,tag,localEvent,cut]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using f j

theorem linearizable (hist : History w t calls log) : Linearizable log (w.state t) := by
  obtain ⟨es,play,shown,f⟩ := realize hist
  exact ⟨es.map Prod.snd,shown,fun id => legal (f id),serial play⟩

end LF.World
