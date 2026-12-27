namespace LF.Examples
open CL Project CM

-- Layouts of the two generations in the one-shard example. The initial
-- cluster wraps from slot 14 to 0 to 1. At W2 every key has a unique home.
def frame (first last : Nat) : Obj :=
  let prior := first < 2
  let cap := if prior then 15 else 31
  let key := fun i =>
    if i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 14 then i
    else if prior then (if i = 0 then 29 else if i = 1 then 44 else 0)
    else if i = 29 then 29 else if i = 13 then 44 else if i = 28 then 59 else 0
  let value := fun i => if key i = 44 then
      if last = 0 then 440 else if prior ∨ last < 3 then 441 else 442
    else 10 * key i
  ⟨⟨1,0,⟨cap,key⟩,none,false⟩,⟨1,0,⟨cap,value⟩,none,false⟩,cap,if prior then 7 else 8,0⟩

def answer (k first last : Nat) : Reply :=
  let f := fun d => frame first (if d = 0 then first else last)
  extractedReply f (f 0).f_cap k 900

def expected (k first last : Nat) : Reply :=
  if k = 59 then (if first < 2 then .get false 900 else .get true 590)
  else .get true (if last = 0 then 440 else if first < 2 ∨ last < 3 then 441 else 442)

def schedules := [44,59].flatMap fun k => (List.range 4).flatMap fun a =>
  ((List.range 4).filter fun b => a ≤ b).map fun b => (k,a,b)

theorem all_schedules : schedules.length = 20 ∧
    schedules.all (fun (k,a,b) => decide (answer k a b = expected k a b)) = true := by decide

theorem delayed : answer 44 0 3 = .get true 441 ∧ answer 44 3 3 = .get true 442 ∧
    answer 59 0 3 = .get false 900 ∧ answer 59 3 3 = .get true 590 := by decide

-- Seeing an uninitialized value for the new key could not be justified
-- either before its publication (a miss) or afterwards (the value is 590).
theorem premature_key {m : View} (h : m 59 = none ∨ m 59 = some 590) :
    ¬ Spec m (.get 59 900) (.get true 0) m := by
  intro s
  cases s with
  | hit visible => simp [visible] at h

end LF.Examples
