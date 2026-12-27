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

namespace Dispatch
-- Extracted from the typed Clang AST of decide in runtime/dispatch.c.
def extracted (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  if ((cap = (0 : UInt64)) ∨ ((64 : UInt64) < cap)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (ready = (0 : UInt64)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.idle⟩ else
  if (now < oldest) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (cap ≤ ready) then ⟨cap.toNat,(0 : UInt64).toNat,.full⟩ else
  if drain then ⟨ready.toNat,(0 : UInt64).toNat,.drain⟩ else
  let room := ((18446744073709551615 : UInt64) - oldest)
  let limit := (if (age < room) then age else room)
  let elapsed := (now - oldest)
  if (limit ≤ elapsed) then ⟨ready.toNat,(0 : UInt64).toNat,.age⟩ else
  ⟨(0 : UInt64).toNat,(limit - elapsed).toNat,.wait⟩

theorem extracted_exact (cap age ready oldest now : UInt64) (drain : Bool) :
    extracted cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  exact exact_word cap age ready oldest now drain
end Dispatch

namespace Dispatch
open CM Project

-- Per-owner ordinals distinguish requests even if keys, values and timestamps
-- coincide. "seen" counts arrivals and "head" counts slots already issued.
structure Stream where
  born : Nat → Nat
  op : Nat → Op
  valid : ∀ i, (op i).valid

structure Slice where
  bid : Nat
  first : Nat
  len : Nat

def ordinals (s : Slice) := (List.range s.len).map (fun i => s.first + i)

def amount (p : Policy) (a : Stream) (seen head now : Nat) (closing : Bool) :=
  (decidePoll p (seen - head) (a.born head) now closing).take

-- A zero-take poll is a stuttering step. It cannot advance the cursor,
-- create a call, or modify the birth timestamp at the head.
inductive Trace (p : Policy) (a : Stream) : Nat → Nat → List Slice → Prop
  | start : Trace p a 0 0 []
  | arrive {seen head xs more} (prev : Trace p a seen head xs) (grown : seen ≤ more) :
      Trace p a more head xs
  | send {seen head xs now closing bid}
      (prev : Trace p a seen head xs)
      (fresh : ∀ s ∈ xs, s.bid ≠ bid)
      (time : now ≤ maxTime)
      (arrived : ∀ j, j < seen → a.born j ≤ now)
      (pos : 0 < amount p a seen head now closing) :
      Trace p a seen (head + amount p a seen head now closing)
        (xs ++ [⟨bid,head,amount p a seen head now closing⟩])

variable {p : Policy} {a : Stream} {seen head : Nat} {xs : List Slice}

theorem partition (t : Trace p a seen head xs) :
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    ∀ s ∈ xs, 0 < s.len ∧ s.len ≤ 64 ∧ s.first + s.len ≤ head := by
  induction t with
  | start => simp
  | arrive _ grown ih => exact ⟨Nat.le_trans ih.1 grown,ih.2⟩
  | @send seen head xs now closing bid _ _ _ _ pos ih =>
    have b : amount p a seen head now closing ≤ seen - head ∧
        amount p a seen head now closing ≤ 64 := take_le _ _ _ _ _
    have h := ih.1
    refine ⟨by omega,?_,?_⟩
    · rw [List.flatMap_append,ih.2.1,List.range_add]
      simp [ordinals]
    · intro s mem
      rcases List.mem_append.mp mem with old|last
      · obtain ⟨one,fit,done⟩ := ih.2.2 s old
        exact ⟨one,fit,by omega⟩
      · have e := List.mem_singleton.mp last
        subst s
        exact ⟨pos,b.2,Nat.le_refl _⟩

theorem prefix_once (t : Trace p a seen head xs) (j : Nat) :
    (xs.flatMap ordinals).count j = if j < head then 1 else 0 := by
  rw [(partition t).2.1]
  by_cases h : j < head
  · rw [if_pos h]
    have lo := List.count_pos_iff.mpr (List.mem_range.mpr h)
    have hi := List.nodup_iff_count.mp (List.nodup_range (n:=head)) j
    omega
  · rw [if_neg h]
    exact List.count_eq_zero_of_not_mem (by simpa using h)

theorem locate (t : Trace p a seen head xs) {j : Nat} (done : j < head) :
    ∃ s ∈ xs, ∃ i < s.len, j = s.first + i := by
  have m := List.mem_range.mpr done
  rw [← (partition t).2.1] at m
  obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp m
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp hi
  exact ⟨s,hs,i,List.mem_range.mp mem,eq.symm⟩

private theorem fresh_id (items : List Slice) : ∃ b, ∀ s ∈ items, s.bid ≠ b := by
  suffices ∃ b, ∀ s ∈ items, s.bid < b by
    obtain ⟨b,h⟩ := this
    exact ⟨b,fun s hs => Nat.ne_of_lt (h s hs)⟩
  induction items with
  | nil => exact ⟨0,by simp⟩
  | cons s tail ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+s.bid+1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with same|old
    · subst z; omega
    · have := h z old; omega

-- Stop admissions. At a fixed observation time all pending arrivals are
-- ready. The bound counts successful calls, independent of their durations.
theorem finish {head : Nat} {xs : List Slice} (t : Trace p a seen head xs) (v : Valid p) (now : Nat)
    (time : now ≤ maxTime) (arrived : ∀ j, j < seen → a.born j ≤ now) :
    ∃ extra, Trace p a seen seen (xs ++ extra) ∧ extra.length ≤ seen - head := by
  have h := (partition t).1
  by_cases same : head = seen
  · subst head
    exact ⟨[],by simpa using t,by simp⟩
  have short := drain_progress v (ready:=seen-head) (by omega) (arrived head (by omega)) time
  let len := amount p a seen head now true
  have shrink : seen - head - len < seen - head := short.2.1
  obtain ⟨b,fresh⟩ := fresh_id xs
  have step := Trace.send (closing:=true) t fresh time arrived (show 0 < len by omega)
  obtain ⟨rest,final,small⟩ := finish step v now time arrived
  change rest.length ≤ seen - (head + len) at small
  refine ⟨⟨b,head,len⟩ :: rest,by simpa [len] using final,?_⟩
  rw [List.length_cons]
  omega
termination_by seen - head
decreasing_by
  change seen - (head + len) < seen - head
  omega

-- Other owners may populate unrelated batch IDs in the shared input.
def Linked (a : Stream) (xs : List Slice) (d : Batch.Input) : Prop :=
  ∀ s ∈ xs, d.size s.bid = s.len ∧
    ∀ i < s.len, d.ops (Batch.addr s.bid i) = a.op (s.first + i)

theorem link_exists (t : Trace p a seen head xs) : ∃ d, Linked a xs d := by
  induction t with
  | start => exact ⟨⟨fun _ => 0,a.op,fun _ => by simp,a.valid⟩,by simp [Linked]⟩
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    obtain ⟨d,old⟩ := ih
    let k := amount p a seen head now closing
    have fit : k ≤ 64 := (take_le p (seen-head) (a.born head) now closing).2
    let next : Batch.Input :=
      { size := fun b => if b = bid then k else d.size b
        ops := fun id => if id / 64 = bid then a.op (head + id % 64) else d.ops id
        fits := by intro b; split; exact fit; exact d.fits b
        valid := by intro id; split; apply a.valid; apply d.valid }
    refine ⟨next,?_⟩
    intro s mem
    rcases List.mem_append.mp mem with prev|last
    · have diff := fresh s prev
      simp only [next,Batch.addr_batch,if_neg diff]
      exact old s prev
    · have e := List.mem_singleton.mp last
      subst s
      refine ⟨by simp [next,k],?_⟩
      intro i hi
      have bound : i < k := hi
      simp [next,Batch.addr_batch,Batch.addr_slot,Nat.mod_eq_of_lt (show i < 64 by omega)]

end Dispatch

namespace Dispatch
open CM Project Batch

variable {p : Policy} {a : Stream} {seen head n : Nat} {xs : List Slice}
  {d : Input} {sched : List Block} {permits : Nat → Permit}
  {seed out : Results} {tables : Tables}

-- A constructive schedule witnesses that the bridge to M12 is inhabited.
-- Soundness below permits arbitrary admitted interleavings with other calls.
def sequential (n : Nat) (d : Input) (xs : List Slice) :=
  xs.flatMap fun s => script n d s.bid

private theorem filter_script (n : Nat) (d : Input) (b k : Nat) :
    (script n d b).filter (fun z => z.batch == k) =
    if b = k then script n d b else [] := by
  split
  · apply List.filter_eq_self.mpr
    simp [script]; grind
  · apply List.filter_eq_nil_iff.mpr
    simp [script]; grind

theorem sequential_projection (t : Trace p a seen head xs) (n : Nat) (d : Input) (k : Nat) :
    let items := (sequential n d xs).filter (fun z => z.batch == k)
    ((∃ s ∈ xs, s.bid = k) → items = script n d k) ∧
    ((∀ s ∈ xs, s.bid ≠ k) → items = []) := by
  induction t with
  | start => simp [sequential]
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    simp only [sequential,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,filter_script] at ih ⊢
    by_cases same : bid = k
    · subst k
      rw [if_pos rfl,ih.2 fresh]
      rw [List.nil_append]
      refine ⟨fun _ => rfl,?_⟩
      intro absent
      exact (absent ⟨bid,head,amount p a seen head now closing⟩ (by simp) rfl).elim
    · rw [if_neg same,List.append_nil]
      constructor
      · rintro ⟨s,m,e⟩
        rcases List.mem_append.mp m with old|last
        · exact ih.1 ⟨s,old,e⟩
        · rw [List.mem_singleton.mp last] at e
          exact (same e).elim
      · intro absent
        exact ih.2 (fun s hs => absent s (List.mem_append_left _ hs))

theorem realizable (t : Trace p a seen head xs) (n : Nat) :
    ∃ d, Linked a xs d ∧ Admitted n d (sequential n d xs) ∧
    ∀ s ∈ xs, Complete n d (sequential n d xs) s.bid := by
  obtain ⟨d,ok⟩ := link_exists t
  refine ⟨d,ok,?_,fun s mem => (sequential_projection t n d s.bid).1 ⟨s,mem,rfl⟩⟩
  intro k
  have h := sequential_projection t n d k
  by_cases present : ∃ s ∈ xs, s.bid = k
  · rw [h.1 present]; exact List.prefix_refl _
  · rw [h.2 (fun s hs same => present ⟨s,hs,same⟩)]; exact List.nil_prefix

def ResultsMatch (a : Stream) (head : Nat) (xs : List Slice)
    (sched : List Block) (permits : Nat → Permit) (out : Results) : Prop :=
  ∀ j < head, ∃ s ∈ xs, ∃ i < s.len, j = s.first + i ∧
    let id := addr s.bid i
    (writes (expand sched)).count id = 1 ∧
    ∃ old new, Good old ∧ Good new ∧ Exec old (a.op j) (permits id) (out id) new ∧
      Spec (view old) (a.op j) (out id) (view new)

theorem replies (t : Trace p a seen head xs) (wire : Linked a xs d)
    (width : 0 < n) (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (hist : Run n d permits seed (writes (expand sched)) tables out) :
    ResultsMatch a head xs sched permits out := by
  intro j applied
  obtain ⟨s,mem,i,inside,eq⟩ := locate t applied
  obtain ⟨size,op⟩ := wire s mem
  have item := all_results width hist (done s mem) (i:=i) (by rwa [size])
  dsimp only at item
  rw [op i inside,← eq] at item
  exact ⟨s,mem,i,inside,eq,item⟩

theorem verified (t : Trace p a seen head xs) (width : WidthOK n)
    (wire : Linked a xs d) (ad : Admitted n d sched)
    (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (permits : Nat → Permit) (seed : Results) :
    let ids := writes (expand sched)
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    (∃ s out, Run n d permits seed ids s out) ∧
    ∀ s out, Run n d permits seed ids s out →
      Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) ∧
      ResultsMatch a head xs sched permits out ∧
      (∀ j, j ∉ ids → out j = seed j) ∧
      (Quiescent n d sched → ∃ after, Retire n d sched s after ∧ DrainedMap n (closeState s) after) := by
  obtain ⟨_,runs,sound⟩ := (Batch.verified n d width).2 sched permits seed ad
  refine ⟨(partition t).1,(partition t).2.1,runs,?_⟩
  intro s answers hist
  obtain ⟨_,linearized,unchanged,_,can,drained⟩ := sound s answers hist
  refine ⟨linearized,replies t wire width.1 done hist,unchanged,?_⟩
  intro quiet
  obtain ⟨after,retired⟩ := can quiet
  exact ⟨after,retired,drained after retired⟩

-- A finite, closed input can be completely issued and served. This is an
-- existence result under successful polling, not a fairness assumption.
theorem closed_service (t : Trace p a seen head xs) (valid : Valid p)
    (now : Nat) (time : now ≤ maxTime) (arrived : ∀ i, i < seen → a.born i ≤ now)
    (width : WidthOK n) (permits : Nat → Permit) (seed : Results) :
    ∃ extra d s out, let all := xs ++ extra
      let order := sequential n d all
      Trace p a seen seen all ∧ extra.length ≤ seen - head ∧
      Linked a all d ∧ Admitted n d order ∧
      Run n d permits seed (writes (expand order)) s out ∧
      Linearizable ((events d out (expand order)).filterMap visible) (contents n s) ∧
      ResultsMatch a seen all order permits out := by
  obtain ⟨extra,stopped,bound⟩ := finish t valid now time arrived
  obtain ⟨d,wire,ad,done⟩ := realizable stopped n
  obtain ⟨_,_,⟨s,out,hist⟩,sound⟩ := verified stopped width wire ad done permits seed
  have ok := sound s out hist
  exact ⟨extra,d,s,out,stopped,bound,wire,ad,hist,ok.1,ok.2.1⟩

end Dispatch

#print axioms Dispatch.exact_word
#print axioms Dispatch.take_le
#print axioms Dispatch.idle
#print axioms Dispatch.invalid_cap
#print axioms Dispatch.future_head
#print axioms Dispatch.live
#print axioms Dispatch.progress
#print axioms Dispatch.zero_age
#print axioms Dispatch.wait_exact
#print axioms Dispatch.wake
#print axioms Dispatch.full_first
#print axioms Dispatch.drain_progress
#print axioms Dispatch.stable_deadline
#print axioms Dispatch.wake_serves
#print axioms Dispatch.latency_bound
#print axioms Dispatch.extracted_exact
#print axioms Dispatch.partition
#print axioms Dispatch.prefix_once
#print axioms Dispatch.locate
#print axioms Dispatch.finish
#print axioms Dispatch.link_exists
#print axioms Dispatch.sequential_projection
#print axioms Dispatch.realizable
#print axioms Dispatch.replies
#print axioms Dispatch.verified
#print axioms Dispatch.closed_service
