namespace Dispatch

structure Policy where
  cap : Nat
  age : Nat
  deriving BEq, DecidableEq, Repr

inductive Trigger where
  | invalid | idle | wait | full | age | drain
  deriving BEq, DecidableEq, Repr

structure Decision where
  take : Nat
  delay : Nat
  trigger : Trigger
  deriving BEq, DecidableEq, Repr

def maxTime : Nat := 2^64 - 1
def Valid (p : Policy) : Prop := 0 < p.cap ∧ p.cap ≤ 64
def deadline (p : Policy) (oldest : Nat) := min (oldest + p.age) maxTime

-- Only the mathematical specification adds the age to the timestamp.
def decidePoll (p : Policy) (ready oldest now : Nat) (drain : Bool) : Decision :=
  if p.cap = 0 ∨ 64 < p.cap then ⟨0,0,.invalid⟩
  else if ready = 0 then ⟨0,0,.idle⟩
  else if now < oldest then ⟨0,0,.invalid⟩
  else if p.cap ≤ ready then ⟨p.cap,0,.full⟩
  else if drain then ⟨ready,0,.drain⟩
  else
    let limit := min p.age (maxTime - oldest)
    let elapsed := now - oldest
    if limit ≤ elapsed then ⟨ready,0,.age⟩
    else ⟨0,limit - elapsed,.wait⟩

-- This second definition performs every comparison and subtraction in UInt64.
-- Only the returned fields are widened to Nat for the specification.
def wordPoll (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  if cap = 0 ∨ 64 < cap then ⟨0,0,.invalid⟩
  else if ready = 0 then ⟨0,0,.idle⟩
  else if now < oldest then ⟨0,0,.invalid⟩
  else if cap ≤ ready then ⟨cap.toNat,0,.full⟩
  else if drain then ⟨ready.toNat,0,.drain⟩
  else
    let room := 18446744073709551615 - oldest
    let limit := if age < room then age else room
    let elapsed := now - oldest
    if limit ≤ elapsed then ⟨ready.toNat,0,.age⟩
    else ⟨0,(limit - elapsed).toNat,.wait⟩

theorem exact_word (cap age ready oldest now : UInt64) (drain : Bool) :
    wordPoll cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  have zero (n : UInt64) : n = 0 ↔ n.toNat = 0 := UInt64.toNat_inj.symm
  have bound : oldest ≤ 18446744073709551615 := by
    rw [UInt64.le_iff_toNat_le]
    have := oldest.toNat_lt
    change oldest.toNat ≤ 18446744073709551615
    omega
  let room := 18446744073709551615 - oldest
  let limit := if age < room then age else room
  have exactRoom : room.toNat = maxTime - oldest.toNat :=
    UInt64.toNat_sub_of_le _ _ bound
  have exactLimit : limit.toNat = min age.toNat (maxTime - oldest.toNat) := by
    unfold limit
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega
  unfold wordPoll decidePoll
  dsimp only
  simp only [zero, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    show (64 : UInt64).toNat = 64 from rfl]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  next later =>
    split
    · rfl
    split
    · rfl
    have clock : oldest ≤ now := UInt64.le_iff_toNat_le.mpr (by omega)
    have elapsed := UInt64.toNat_sub_of_le _ _ clock
    change (if limit.toNat ≤ (now-oldest).toNat then _ else
      (⟨0,(limit - (now-oldest)).toNat,.wait⟩ : Decision)) = _
    rw [elapsed,exactLimit]
    split
    · rfl
    next before =>
      have safe : now - oldest ≤ limit := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ safe,elapsed,exactLimit]

theorem take_le (p : Policy) (ready oldest now : Nat) (drain : Bool) :
    (decidePoll p ready oldest now drain).take ≤ ready ∧
    (decidePoll p ready oldest now drain).take ≤ 64 := by
  unfold decidePoll
  dsimp only
  repeat' split
  all_goals simp only <;> omega

variable {p : Policy} {ready oldest now : Nat} {drain : Bool}

theorem idle (valid : Valid p) :
    decidePoll p 0 oldest now drain = ⟨0,0,.idle⟩ := by
  unfold Valid at valid
  simp [decidePoll,show ¬ (p.cap = 0 ∨ 64 < p.cap) by omega]

theorem invalid_cap (bad : ¬ Valid p) :
    decidePoll p ready oldest now drain = ⟨0,0,.invalid⟩ := by
  unfold Valid at bad
  rw [decidePoll, if_pos (show p.cap = 0 ∨ 64 < p.cap by omega)]

theorem future_head (nonempty : 0 < ready) (backwards : now < oldest) :
    decidePoll p ready oldest now drain = ⟨0,0,.invalid⟩ := by
  simp [decidePoll,Nat.ne_of_gt nonempty,backwards]

-- The decision for a live head is exactly a comparison with the mathematical
-- deadline clipped to the last representable timestamp.
theorem live (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    decidePoll p ready oldest now drain =
      if p.cap ≤ ready then ⟨p.cap,0,.full⟩
      else if drain then ⟨ready,0,.drain⟩
      else if deadline p oldest ≤ now then ⟨ready,0,.age⟩
      else ⟨0,deadline p oldest - now,.wait⟩ := by
  unfold Valid at valid
  have e : min p.age (maxTime - oldest) ≤ now - oldest ↔ deadline p oldest ≤ now := by
    unfold deadline
    omega
  have d : min p.age (maxTime - oldest) - (now - oldest) = deadline p oldest - now := by
    unfold deadline
    omega
  simp only [decidePoll,if_neg (show ¬ (p.cap = 0 ∨ 64 < p.cap) by omega),
    if_neg (Nat.ne_of_gt nonempty),if_neg (Nat.not_lt.mpr clock),e,d]

theorem progress (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (due : p.cap ≤ ready ∨ drain = true ∨ deadline p oldest ≤ now) :
    (decidePoll p ready oldest now drain).take = min p.cap ready ∧
    0 < (decidePoll p ready oldest now drain).take := by
  rw [live valid nonempty clock time]
  split
  next h => exact ⟨(Nat.min_eq_left h).symm,valid.1⟩
  next h =>
    rw [Nat.min_eq_right (by omega : ready ≤ p.cap)]
    split
    · exact ⟨rfl,nonempty⟩
    next open_ =>
      rw [if_pos (due.resolve_left h |>.resolve_left open_)]
      exact ⟨rfl,nonempty⟩

theorem zero_age (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (zero : p.age = 0) :
    (decidePoll p ready oldest now drain).take = min p.cap ready :=
  (progress valid nonempty clock time (.inr (.inr (by unfold deadline; omega)))).1

theorem wait_exact (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    (decidePoll p ready oldest now drain).trigger = .wait ↔
      ready < p.cap ∧ drain = false ∧ now < deadline p oldest := by
  rw [live valid nonempty clock time]
  cases drain <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  all_goals repeat' split
  all_goals simp <;> omega

theorem wake (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait) :
    let d := decidePoll p ready oldest now drain
    d.take = 0 ∧ 0 < d.delay ∧ now + d.delay = deadline p oldest ∧
      now + d.delay ≤ maxTime ∧ now + d.delay ≤ oldest + p.age := by
  obtain ⟨small,open_,early⟩ := (wait_exact valid nonempty clock time).mp wait
  rw [live valid nonempty clock time,if_neg (Nat.not_le.mpr small),open_,if_neg (by decide),
    if_neg (Nat.not_le.mpr early)]
  unfold deadline at *
  dsimp only
  omega

theorem full_first (valid : Valid p) (clock : oldest ≤ now) (time : now ≤ maxTime)
    (full : p.cap ≤ ready) : decidePoll p ready oldest now drain = ⟨p.cap,0,.full⟩ := by
  rw [live valid (Nat.lt_of_lt_of_le valid.1 full) clock time,if_pos full]

theorem drain_progress (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    let d := decidePoll p ready oldest now true
    d.take = min p.cap ready ∧ ready - d.take < ready ∧ d.delay = 0 := by
  obtain ⟨take,pos⟩ := progress (drain:=true) valid nonempty clock time (.inr (.inl rfl))
  dsimp only
  refine ⟨take,by omega,?_⟩
  rw [live valid nonempty clock time]
  split <;> rfl

-- Earlier polls on the same FIFO head cannot restart its timer.
theorem stable_deadline {later more : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (newer : now ≤ later) (time : later ≤ maxTime) (append : ready ≤ more)
    (first : (decidePoll p ready oldest now drain).trigger = .wait)
    (second : (decidePoll p more oldest later closing).trigger = .wait) :
    (decidePoll p more oldest later closing).delay + (later - now) =
      (decidePoll p ready oldest now drain).delay := by
  have t := (wake valid nonempty clock (Nat.le_trans newer time) first).2.2.1
  have s := (wake valid (Nat.lt_of_lt_of_le nonempty append)
    (Nat.le_trans clock newer) time second).2.2.1
  omega

-- If the waiting prefix is still at the head when its timer is served,
-- even a full queue of newer arrivals cannot push that prefix into another
-- batch. Timer lateness and service time are explicit external hypotheses.
theorem wake_serves {later more : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait)
    (append : ready ≤ more)
    (timer : now + (decidePoll p ready oldest now drain).delay ≤ later)
    (bound : later ≤ maxTime) :
    let d := decidePoll p more oldest later closing
    ready ≤ d.take ∧ d.take = min p.cap more ∧ d.delay = 0 := by
  have small := ((wait_exact valid nonempty clock time).mp wait).1
  have due := (wake valid nonempty clock time wait).2.2.1
  have laterClock : oldest ≤ later := by omega
  have age : deadline p oldest ≤ later := by omega
  have morePos := Nat.lt_of_lt_of_le nonempty append
  have take := (progress (drain:=closing) valid morePos laterClock bound (.inr (.inr age))).1
  dsimp only
  refine ⟨by rw [take]; omega,take,?_⟩
  rw [live valid morePos laterClock bound]
  split
  · rfl
  split
  · rfl
  rfl

theorem latency_bound {later more arrival done jitter service : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait)
    (append : ready ≤ more)
    (timer : now + (decidePoll p ready oldest now drain).delay ≤ later)
    (bound : later ≤ maxTime)
    (poll : later ≤ now + (decidePoll p ready oldest now drain).delay + jitter)
    (inQueue : oldest ≤ arrival ∧ arrival ≤ now)
    (finish : later ≤ done ∧ done ≤ later + service) :
    ready ≤ (decidePoll p more oldest later closing).take ∧
      done - arrival ≤ p.age + jitter + service := by
  have upper := (wake valid nonempty clock time wait).2.2.2.2
  exact ⟨(wake_serves valid nonempty clock time wait append timer bound).1,by omega⟩

end Dispatch
