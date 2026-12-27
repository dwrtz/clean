-- Append after the checked worker and scheduler definitions.
namespace FJ.BadSchedules

-- Ten words, four lanes. Creation of child 1 fails after child 0
-- starts. A later true permission must not restart the launch loop.
def fallback : Layout :=
  ⟨10, width 10 4, plan 10 4 true (fun j => j != 1), by decide, by decide⟩

def one : Pool := {Pool.initial with launched := 1}
def two : Pool := {Pool.initial with launched := 2}

theorem retry_after_denial :
    Reach fallback.s true one ∧ ¬ Reach fallback.s true two := by
  refine ⟨.next .start (.launch _ rfl rfl (by decide)), ?_⟩
  intro r
  exact (by decide : ¬ two.launched ≤ fallback.s) (life_safe _ _ _ r).2.1

theorem launch_without_storage :
    ¬ Reach 1 (hasJobs 10 4 false) one := by
  intro r
  exact (by decide : one.launched ≠ 0) ((life_safe _ _ _ r).2.2.1 rfl)

-- Both completions are legitimate in the pool model. Joining the next
-- handle is still illegal because child 0 has not completed.
def waiting : Pool := (two.finish 1).finish 2

theorem join_unfinished :
    Reach 2 true waiting ∧ ¬ Reach 2 true {waiting with joined := 1} := by
  have a : Reach 2 true one := .next .start (.launch _ rfl rfl (by decide))
  have b : Reach 2 true two := .next a (.launch _ rfl rfl (by decide))
  have c := b.next (.complete _ 1 rfl (.inl (by decide)) rfl)
  refine ⟨c.next (.complete _ 2 rfl (.inr ⟨rfl,rfl⟩) rfl), ?_⟩
  intro r
  exact Bool.noConfusion ((life_safe _ _ _ r).2.2.2.2.1 0 (by decide))

-- Even when every lane has finished, freeing before join is invalid.
theorem free_before_join :
    Reach 2 true (waiting.finish 0) ∧ ¬ Reach 2 true {waiting.finish 0 with closed := true} := by
  refine ⟨join_unfinished.1.next (.complete _ 0 rfl (.inl (by decide)) rfl), ?_⟩
  intro r
  exact (by decide : (0 : Nat) ≠ 2) (released r rfl).2.1

theorem work_before_launch (k : Kernel) (cfg : k.d = fallback) (u : k.World) :
    ¬ k.Event true Pool.initial k.initial 0 Pool.initial u 1 := by
  intro ev
  cases ev with
  | work j f v live launched =>
    rw [cfg] at launched
    change j < 0 ∨ j = 1 ∧ 0 = 1 at launched
    omega

-- The pool alone permits this completion. The coupled machine must
-- reject a worker publishing its result with all three writes pending.
theorem publish_without_work (k : Kernel) (law : k.Laws) (cfg : k.d = fallback) :
    Reach fallback.s true (one.finish 0) ∧ ¬ k.History true (one.finish 0) k.initial 0 := by
  refine ⟨retry_after_denial.1.next (.complete _ 0 rfl (.inl (by decide)) rfl), ?_⟩
  intro hist
  have ready := (k.projects hist).2.2 0 rfl
  have empty := (law.initial 0 ready.1).2
  have len : k.d.len 0 = 0 := ready.2.symm.trans empty
  rw [cfg] at len
  exact (by decide : fallback.len 0 ≠ 0) len

-- If every word clips, each segment contributes its length. Starting
-- the caller at the old final cut skips five hits. Restarting from
-- zero counts the child's three hits twice.
def hits (callerStart : Nat) : Nat :=
  fold (fun j => if j = fallback.s then fallback.n - callerStart else fallback.len j)
    fallback.s fallback.s

theorem wrong_tail :
    hits (fallback.lo fallback.s) = 10 ∧
    hits (fallback.lo (fallback.w - 1)) = 5 ∧ hits 0 = 13 := by decide

end FJ.BadSchedules

#print axioms FJ.BadSchedules.retry_after_denial
#print axioms FJ.BadSchedules.launch_without_storage
#print axioms FJ.BadSchedules.join_unfinished
#print axioms FJ.BadSchedules.free_before_join
#print axioms FJ.BadSchedules.work_before_launch
#print axioms FJ.BadSchedules.publish_without_work
#print axioms FJ.BadSchedules.wrong_tail
