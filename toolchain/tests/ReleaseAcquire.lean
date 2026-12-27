import ReleaseAcquire
open CLean.ReleaseAcquire

-- Executable, nonempty graph spanning rollover. The writer can see a
-- release one operation late. More writes than slots force reuse.
private def traffic : History :=
  ⟨2^64-1,5,4,fun i => i-1,fun j => j+1⟩

#guard traffic.counter 0 == 0xffffffffffffffff
#guard traffic.counter 1 == 0
#guard traffic.counter 4 % 2 == traffic.counter 2 % 2

private def clock (e : Event) :=
  6*e.op + (match e.thread with | .producer => 0 | .consumer => 3) + e.phase.rank

private theorem increasing {o : Orders} {a b : Event} (h : HB o traffic a b) :
    clock a < clock b := by
  induction h with
  | @sb side i j a b _ before =>
    have small : a.rank ≤ 2 := by cases a <;> decide
    simp only [clock]
    omega
  | publish _ _ _ _ obs | reuse _ _ _ _ obs =>
    simp only [traffic] at obs
    simp only [clock, Phase.rank]
    omega
  | trans _ _ l r => exact Nat.lt_trans l r

private theorem consistent (o : Orders) : Coherent o traffic where
  seenReads := by simp [traffic]; omega
  seenWrites := by simp [traffic]; omega
  readMonotone := by simp [traffic]
  writeMonotone := by simp [traffic]
  acyclic _ hb := (Nat.lt_irrefl _ (increasing hb))

private theorem steps : Passed 2 traffic where
  push i n := by
    change i < 5 at n
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  pop j n := by
    change j < 4 at n
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide

private theorem ok : Execution 2 traffic :=
  ⟨by decide,by decide,by decide,consistent _,steps⟩

example : Visible 2 traffic 3 3 := (ok.visible (by decide)).2 rfl
example : ¬Visible 2 traffic 1 3 := fun h => by cases (ok.visible (by decide)).1 h
example : HB synchronized traffic (read 0) (write 2) :=
  ok.coherent.released (by decide) (by decide)
example : HB synchronized traffic (write 3) (read 3) :=
  (ok.initialized (by decide)).2

-- Removing either half of either handshake loses the proof. These
-- witnesses have both guards satisfied and no cycle in the weakened graph,
-- yet opposite data accesses are unordered.
private def weakRead := { synchronized with consumerAcquire := false }
private def weakWrite := { synchronized with consumerRelease := false }

example : Coherent weakRead traffic ∧ Passed 2 traffic ∧
    ¬HB weakRead traffic (write 0) (read 0) ∧ ¬HB weakRead traffic (read 0) (write 0) :=
  ⟨consistent _,steps,noPublication (.inr rfl),fun h => by
    have impossible := increasing h
    exact (by decide : ¬clock (read 0) < clock (write 0)) impossible⟩

example : Coherent weakWrite traffic ∧ Passed 2 traffic ∧
    ¬HB weakWrite traffic (read 0) (write 2) ∧ ¬HB weakWrite traffic (write 2) (read 0) :=
  ⟨consistent _,steps,noReuse (.inl rfl),fun h => by
    have impossible := increasing h
    exact (by decide : ¬clock (write 2) < clock (read 0)) impossible⟩
