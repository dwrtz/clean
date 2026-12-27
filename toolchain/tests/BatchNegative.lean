-- Concrete counterexamples use only the batch model and the M11 map spec.
namespace Batch.Negative
open CM Project

-- Shards 1, 0, 1. The three miss defaults are deliberately different.
def reads : Input where
  size := fun _ => 3
  ops := fun i => if i = 0 then .get 1 100 else if i = 1 then .get 2 200 else .get 5 300
  fits := fun _ => by decide
  valid := by
    intro i
    split
    · exact ⟨by decide,by decide⟩
    split <;> exact ⟨by decide,by decide⟩

theorem execution_order :
    native 2 3 (routeOf 2 reads 0) = some [[1],[0,2]] ∧
    writes (expand (script 2 reads 0)) = [1,0,2] ∧
    (plan 2 (routeOf 2 reads 0) [0,1,2]).length = 2 := by decide

private theorem last_spec {ops : List (Op × Reply)} {op : Op} {r : Reply} {m : View}
    (h : Serial (ops ++ [(op,r)]) m) : ∃ prior, Serial ops prior ∧ Spec prior op r m := by
  generalize eq : ops ++ [(op,r)] = log at h
  cases h with
  | empty => simp at eq
  | @next rest prior action result t earlier step =>
    obtain ⟨rfl,same⟩ := List.append_inj eq (by
      have := congrArg List.length eq
      simp at this
      exact this)
    cases same
    exact ⟨prior,earlier,step⟩

private theorem empty_serial {m : View} (h : Serial [] m) : m = (fun _ => none) := by
  generalize eq : ([] : List (Op × Reply)) = log at h
  cases h with
  | empty => rfl
  | next => simp at eq

-- A writer followed by a read on the same key is not interchangeable
-- with a read followed by that writer.
theorem wrong_order :
    (∃ m, Serial [(.put 5 70,.put true),(.get 5 9,.get true 70)] m) ∧
    (∃ m, Serial [(.get 5 9,.get false 9),(.put 5 70,.put true)] m) ∧
    ∀ m, ¬ Serial [(.get 5 9,.get true 70),(.put 5 70,.put true)] m := by
  refine ⟨⟨_,Serial.next (Serial.next .empty (.write (by decide))) (.hit rfl)⟩,
    ⟨_,Serial.next (Serial.next .empty (.miss rfl)) (.write (by decide))⟩,?_⟩
  intro m run
  obtain ⟨_,first,_⟩ := last_spec (ops := [(.get 5 9,.get true 70)]) run
  obtain ⟨prior,initialState,step⟩ := last_spec (ops := []) first
  have base := empty_serial initialState
  rw [base] at step
  cases step with
  | hit seen => contradiction

-- The first executed slot is slot 1. A naive append-only result array
-- assigns slot 1's miss default to slot 0 and vice versa.
theorem wrong_scatter {p : Nat → Permit} {seed out : Results} {s : Tables}
    (hist : Run 2 reads p seed (writes (expand (script 2 reads 0))) s out) :
    out 1 = .get false 200 ∧ out 1 ≠ .get false 100 := by
  have order := serial hist (once (by decide : 0 < 2) (script_ok 2 reads 0))
  rw [execution_order.2.1] at order
  change Serial [(.get 2 200,out 1),(.get 1 100,out 0),(.get 5 300,out 2)] _ at order
  obtain ⟨_,two,_⟩ := last_spec (ops := [(.get 2 200,out 1),(.get 1 100,out 0)]) order
  obtain ⟨_,one,_⟩ := last_spec (ops := [(.get 2 200,out 1)]) two
  obtain ⟨_,base,step⟩ := last_spec (ops := []) one
  rw [empty_serial base] at step
  generalize out 1 = r at step ⊢
  cases step with
  | hit seen => contradiction
  | miss => decide

def beginReads : Block := ⟨0,.start,[0,1,2]⟩
def firstRead : Block := ⟨0,.run,[1]⟩

theorem duplicate_slot : ¬ Admitted 2 reads [beginReads,firstRead,⟨0,.run,[0,0]⟩] := by
  intro accepted
  have unique : [1,0,0].Nodup := once (by decide) accepted
  exact (by decide : ¬ [1,0,0].Nodup) unique

theorem early_reply : ¬ Admitted 2 reads [beginReads,firstRead,⟨0,.finish,[0,1,2]⟩] := by
  intro accepted
  have early : [Kind.start,.finish] <+: [.start,.run,.finish] :=
    focus_prefix (by decide) accepted 0
  have wrong := List.prefix_iff_eq_take.mp early
  contradiction

theorem wrong_lock : ¬ Admitted 2 reads [beginReads,⟨0,.run,[1,0,2]⟩] := by
  intro accepted
  have valid := block_ok accepted (a := ⟨0,.run,[1,0,2]⟩) (by simp)
  obtain ⟨_,i,_,held⟩ := valid.2 rfl
  have eq : (0 : Nat) = i := held 1 (by simp)
  have ne : (1 : Nat) = i := held 0 (by simp)
  omega

theorem self_cycle (fuel : Nat) : walk 4 (fun _ => some 0) fuel 0 = none := by
  induction fuel with
  | zero => rfl
  | succ f ih => simp [walk,ih]

theorem sentinel_and_bounds :
    walk 64 (fun _ => some 64) 1 63 = some [63] ∧
    walk 64 (fun _ => some 64) 1 64 = some [] ∧
    walk 64 (fun _ => some 64) 1 65 = none ∧
    walk 3 (fun _ => some 64) 1 3 = none ∧
    walk 3 (fun _ => none) 1 2 = none ∧
    native 4 65 (fun _ => 0) = none := by decide

-- The abstract map admits a no-effect failure, but an actual M9 overwrite
-- cannot fail, even when both allocations would be denied.
theorem refused_overwrite {o t : Obj} {k old v : Nat} {p : Permit}
    (good : Good o) (valid : (Op.put k v).valid) (present : Maps o k old) :
    ¬ Exec o (.put k v) p (.put false) t := by
  intro body
  rcases (put_failure good valid body).1 with zero|growth
  · exact present.1 zero
  · exact growth.1.1 _ present

end Batch.Negative

#print axioms Batch.Negative.execution_order
#print axioms Batch.Negative.wrong_order
#print axioms Batch.Negative.wrong_scatter
#print axioms Batch.Negative.duplicate_slot
#print axioms Batch.Negative.early_reply
#print axioms Batch.Negative.wrong_lock
#print axioms Batch.Negative.self_cycle
#print axioms Batch.Negative.sentinel_and_bounds
#print axioms Batch.Negative.refused_overwrite
