-- Append after the checked shard, history, linearization and lifetime modules.
namespace CM.Negative
open CL Project

-- A put of 5 and a get of 9 both route to shard 1 with four locks.
def insert : Op := .put 5 42
def fetch : Op := .get 9 123
def held : State := (initial.move 0 (.waiting insert)).move 0 (.locked insert)
def waiting : State := held.move 1 (.waiting fetch)

private theorem held_ok : History 4 [.invoke 0 insert,.silent] held :=
  .next (.next .start (.invoke 0 insert rfl (by simp [insert,Op.valid,maxWord])))
    (.acquire 0 insert rfl (by
      intro a
      by_cases eq : a = 0 <;> simp [initial,State.move,set,eq,Phase.holds]))

theorem same_shard :
    History 4 [.invoke 0 insert,.silent,.invoke 1 fetch] waiting ∧
    ∀ es, ¬ History 4 es (waiting.move 1 (.locked fetch)) := by
  refine ⟨.next held_ok (.invoke 1 fetch rfl (by simp [fetch,Op.valid,maxWord])),?_⟩
  intro es hist
  have clash := (safe hist).unique 1 0 1 rfl rfl
  contradiction

-- Positive control. Changing only the key of the second call makes a
-- simultaneous pair of lock holders reachable.
theorem separate_shards :
    let other := Op.get 10 123
    let both := (held.move 1 (.waiting other)).move 1 (.locked other)
    History 4 [.invoke 0 insert,.silent,.invoke 1 other,.silent] both ∧
    Phase.holds 4 1 (both.phase 0) ∧ Phase.holds 4 2 (both.phase 1) := by
  let other := Op.get 10 123
  have firstCall := held_ok.next (.invoke 1 other rfl (by simp [other,Op.valid,maxWord]))
  refine ⟨firstCall.next (.acquire 1 other rfl ?_),rfl,rfl⟩
  intro a
  by_cases one : a = 1 <;> by_cases zero : a = 0 <;>
    simp [State.move,held,initial,set,one,zero,Phase.holds,other,insert,index,Op.key]

-- A blocked caller remains live even if no one else owns its mutex.
theorem abandon_waiter :
    let s := initial.move 1 (.waiting fetch)
    History 4 [.invoke 1 fetch] s ∧ (∀ i, Free 4 s i) ∧ (∀ after, ¬ Close 4 s after) := by
  refine ⟨.next .start (.invoke 1 fetch rfl (by simp [fetch,Op.valid,maxWord])),?_,?_⟩
  · intro i a
    by_cases eq : a = 1 <;> simp [initial,State.move,set,eq,Phase.holds]
  · intro after close
    exact close.1 1

-- Even a call that has unlocked still has to return before destruction.
theorem abandon_reply :
    ∃ s es r, History 4 es s ∧ s.phase 0 = .ready insert r ∧ (∀ i, Free 4 s i) ∧ (∀ after, ¬ Close 4 s after) := by
  obtain ⟨r,t,run⟩ := exists_exec ((safe held_ok).good (index 4 insert))
    (show insert.valid by simp [insert,Op.valid,maxWord]) (fun _ => true)
  have done := held_ok.next (.applyOp 0 insert _ r t rfl run)
  have unlocked := done.next (.unlock 0 insert r rfl)
  refine ⟨_,_,r,unlocked,rfl,?_,?_⟩
  · intro i a
    by_cases eq : a = 0 <;> simp [held,initial,State.move,set,eq,Phase.holds]
  · intro after close
    exact close.1 0

theorem duplicate_reply {n id : Nat} {s : State} {es : List Event} {op : Op} {r : Reply}
    (trace : es.filterMap (localEvent id) =
      [.invoke id op,.point id op r,.reply id r,.reply id r]) : ¬ History n es s := by
  intro run
  rw [per_call run] at trace
  cases h : s.phase id <;> simp [h,Phase.events] at trace

private theorem last_spec {ops : List (Op × Reply)} {op : Op} {r : Reply} {m : View}
    (h : Serial (ops ++ [(op,r)]) m) : ∃ prior, Serial ops prior ∧ Spec prior op r m := by
  generalize eq : ops ++ [(op,r)] = log at h
  cases h with
  | empty => simp at eq
  | @next rest prior action result t earlier step =>
    have parts := List.append_inj' eq (by simp)
    obtain ⟨rfl,rfl,rfl⟩ : ops = rest ∧ op = action ∧ r = result := by simpa using parts
    exact ⟨_,earlier,step⟩

-- A conflicting read serialized after a successful update cannot see the old value.
theorem stale_read (prior : List (Op × Reply)) (m : View) :
    ¬ Serial ((prior ++ [(.put 5 42,.put true)]) ++ [(.get 5 11,.get true 11)]) m := by
  intro log
  obtain ⟨_,before,read⟩ := last_spec log
  obtain ⟨_,_,write⟩ := last_spec before
  cases write
  cases read with
  | hit seen => simp at seen

theorem changed_on_failure {o t : Obj} {k v : Nat} {p : Permit}
    (ok : Good o) (legal : (Op.put k v).valid) (changed : view t ≠ view o) :
    ¬ Exec o (.put k v) p (.put false) t := by
  intro run
  have spec := (refines ok legal run).2
  generalize prior : view o = a at spec changed
  generalize final : view t = b at spec changed
  cases spec
  exact changed rfl

-- Failure at the third lock cannot publish, leak the first two locks,
-- or cause a destruction attempt on the failed lock.
theorem partial_init :
    create 4 true (fun i => i != 2) = ⟨true,true,[0,1],[1,0],none⟩ :=
  startup_denied (n := 4) (j := 2) (p := fun i => i != 2)
    (by unfold WidthOK; decide) (by decide) (by intro i lt; simp; omega) rfl

theorem wrong_release (before after : Tables) :
    ¬ Tear 2 before after [some 0,some 1,none] ∧
    ¬ Tear 2 before after [some 1,some 1,none] ∧
    ¬ Tear 2 before after [some 1,none,some 0] := by
  refine ⟨?_,?_,?_⟩ <;> intro run <;> have eq := tear_order run <;> revert eq <;> decide

end CM.Negative

#print axioms CM.Negative.same_shard
#print axioms CM.Negative.separate_shards
#print axioms CM.Negative.abandon_waiter
#print axioms CM.Negative.abandon_reply
#print axioms CM.Negative.duplicate_reply
#print axioms CM.Negative.stale_read
#print axioms CM.Negative.changed_on_failure
#print axioms CM.Negative.partial_init
#print axioms CM.Negative.wrong_release
