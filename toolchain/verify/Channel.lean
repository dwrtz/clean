import Std

/-!
A bounded single-producer, single-consumer ring. Cursors count logical
positions. Only physical addressing uses remainder. A producer observes
a released read cursor, a consumer a published write cursor. The peer's
cursor may be stale. See Channel.md for the memory-order assumptions.
-/
namespace CLean.Channel

variable {α : Type u} {cap i j : Nat}

/-- Two positions less than a full turn apart cannot alias, even across zero. -/
theorem separate (ordered : i < j) (near : j < i + cap) : i % cap ≠ j % cap := by
  have bound := Nat.mod_lt i (show 0 < cap by omega)
  have offset : j % cap = (i % cap + (j - i)) % cap := by
    rw [Nat.mod_add_mod, show i + (j - i) = j by omega]
  rw [offset]
  by_cases small : i % cap + (j - i) < cap
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
        Nat.mod_eq_of_lt (show i % cap + (j - i) - cap < cap by omega)]
    omega

structure Ring (α : Type u) where
  read : Nat
  write : Nat
  slots : Nat → α

def empty (storage : Nat → α) : Ring α := ⟨0, 0, storage⟩

/-- Only occupied slots have specified contents. No initialization of
free storage is required. The list is a specification, never read by step. -/
structure Valid (cap : Nat) (s : Ring α) (q : List α) : Prop where
  count : s.write = s.read + q.length
  capacity : q.length ≤ cap
  contents : ∀ k (h : k < q.length), s.slots ((s.read + k) % cap) = q[k]

variable {s : Ring α} {q : List α} {released published : Nat}

theorem empty_valid (storage : Nat → α) : Valid cap (empty storage) [] :=
  ⟨rfl, Nat.zero_le _, by simp⟩

/-- A reader may use [read, published) and a writer [write, released + cap).
This covers whole batches, including a batch split across the end of storage. -/
theorem disjoint (hr : released ≤ s.read) (hw : published ≤ s.write)
    (reader : s.read ≤ i ∧ i < published) (writer : s.write ≤ j ∧ j < released + cap) :
    i % cap < cap ∧ j % cap < cap ∧ i % cap ≠ j % cap := by
  have pos : 0 < cap := by omega
  exact ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, separate (by omega) (by omega)⟩

inductive Op (α : Type u)
  | push (released : Nat) (value : α)
  | pop (published : Nat)

/-- A stale observation can delay an operation. It cannot confer a slot
that the other party has yet to release. -/
def Observed (s : Ring α) : Op α → Prop
  | .push r _ => r ≤ s.read
  | .pop w => w ≤ s.write

structure Result (α : Type u) where
  state : Ring α
  accepted : List α
  delivered : List α

def idle (s : Ring α) : Result α := ⟨s, [], []⟩

def put (cap : Nat) (s : Ring α) (x : α) : Ring α :=
  { s with write := s.write + 1, slots := fun k => if k = s.write % cap then x else s.slots k }

/-- Failed admission preserves both cursors and all storage. The logs
contain successful events only. Data comes from the actual physical slot. -/
def step (cap : Nat) (s : Ring α) : Op α → Result α
  | .push r x =>
      if s.write < r + cap then ⟨put cap s x, [x], []⟩ else idle s
  | .pop w =>
      if s.read < w then ⟨{s with read := s.read + 1}, [], [s.slots (s.read % cap)]⟩ else idle s

theorem push_safe (h : Valid cap s q) (hr : released ≤ s.read)
    (space : s.write < released + cap) (x : α) :
    q.length < cap ∧ s.write % cap < cap ∧
    (∀ i, s.read ≤ i → i < s.write →
      (put cap s x).slots (i % cap) = s.slots (i % cap)) ∧
    Valid cap (put cap s x) (q ++ [x]) := by
  have count := h.count
  have free : q.length < cap := by omega
  have frame : ∀ i, s.read ≤ i → i < s.write →
      (put cap s x).slots (i % cap) = s.slots (i % cap) := by
    intro i lo hi
    exact if_neg (separate hi (by omega))
  refine ⟨free, Nat.mod_lt _ (by omega), frame, ?_, ?_, ?_⟩
  · simp [put, count, Nat.add_assoc]
  · simpa using free
  · intro k hk
    change (put cap s x).slots ((s.read + k) % cap) = _
    by_cases old : k < q.length
    · rw [frame _ (by omega) (by omega), List.getElem_append_left old]
      exact h.contents k old
    · simp only [List.length_append, List.length_cons, List.length_nil] at hk
      have last : k = q.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp [put, last, count]

theorem pop_safe (h : Valid cap s q) (hw : published ≤ s.write)
    (ready : s.read < published) :
    s.read % cap < cap ∧ ∃ tail, q = s.slots (s.read % cap) :: tail ∧
        Valid cap {s with read := s.read + 1} tail := by
  have count := h.count
  have size := h.capacity
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  cases q with
  | nil => simp at count; omega
  | cons x xs =>
    simp only [List.length_cons] at count size
    refine ⟨xs, ?_, ?_, by omega, ?_⟩
    · have head := h.contents 0 (by simp)
      simpa using congrArg (fun y => y :: xs) head.symm
    · change s.write = s.read + 1 + xs.length
      omega
    · intro k hk
      change s.slots ((s.read + 1 + k) % cap) = _
      rw [show s.read + 1 + k = s.read + (k + 1) by omega]
      exact h.contents (k + 1) (by simpa)

/-- Every delivered item consumes one new logical position, even when
several items have the same value. Occupancy never exceeds capacity. -/
def Sound (cap : Nat) (s : Ring α) (q : List α) (out : Result α) : Prop :=
  ∃ rest, Valid cap out.state rest ∧
    q ++ out.accepted = out.delivered ++ rest ∧
    out.state.read = s.read + out.delivered.length ∧
    out.state.write = s.write + out.accepted.length

theorem idle_sound (h : Valid cap s q) : Sound cap s q (idle s) :=
  ⟨q, h, List.append_nil q, rfl, rfl⟩

theorem step_sound (h : Valid cap s q) {op : Op α} (obs : Observed s op) :
    Sound cap s q (step cap s op) := by
  cases op with
  | push r x =>
    by_cases space : s.write < r + cap
    · rw [step, if_pos space]
      exact ⟨_, (push_safe h obs space x).2.2.2, rfl, rfl, rfl⟩
    · rw [step, if_neg space]
      exact idle_sound h
  | pop w =>
    by_cases ready : s.read < w
    · rw [step, if_pos ready]
      obtain ⟨_, tail, eq, valid⟩ := pop_safe h obs ready
      exact ⟨tail, valid, (List.append_nil q).trans eq, rfl, rfl⟩
    · rw [step, if_neg ready]
      exact idle_sound h

def Result.follow (a b : Result α) : Result α :=
  ⟨b.state, a.accepted ++ b.accepted, a.delivered ++ b.delivered⟩

def pair (cap : Nat) (s : Ring α) (first second : Op α) : Result α :=
  let a := step cap s first
  a.follow (step cap a.state second)

/-- With fixed observations, a push and pop commute. Both may succeed
at once since their accesses are disjoint. Either may also be blocked. -/
theorem commute (hr : released ≤ s.read) (hw : published ≤ s.write) (x : α) (cap : Nat) :
    pair cap s (.push released x) (.pop published) =
    pair cap s (.pop published) (.push released x) := by
  by_cases space : s.write < released + cap
  · by_cases ready : s.read < published
    · have sep := (disjoint hr hw ⟨Nat.le_refl _, ready⟩ ⟨Nat.le_refl _, space⟩).2.2
      simp [pair, step, space, ready, Result.follow, put, sep]
    · simp [pair, step, space, ready, Result.follow, put, idle]
  · by_cases ready : s.read < published <;>
      simp [pair, step, space, ready, Result.follow, idle]

def run (cap : Nat) (s : Ring α) : List (Op α) → Result α
  | [] => idle s
  | op :: ops =>
      let a := step cap s op
      a.follow (run cap a.state ops)

/-- Check the observed cursor against the peer at each operation. -/
def Coherent (cap : Nat) (s : Ring α) : List (Op α) → Prop
  | [] => True
  | op :: ops => Observed s op ∧ Coherent cap (step cap s op).state ops

theorem run_sound (h : Valid cap s q) {ops : List (Op α)} (obs : Coherent cap s ops) :
    Sound cap s q (run cap s ops) := by
  induction ops generalizing s q with
  | nil => exact idle_sound h
  | cons op ops ih =>
    obtain ⟨first, later⟩ := obs
    obtain ⟨mid, valid, fifo, reads, writes⟩ := step_sound h first
    obtain ⟨rest, done, fifo', reads', writes'⟩ := ih valid later
    refine ⟨rest, done, ?_, ?_, ?_⟩
    · simp only [run, Result.follow]
      rw [← List.append_assoc, fifo, List.append_assoc, fifo', List.append_assoc]
    · simp only [run, Result.follow, List.length_append, reads', reads, Nat.add_assoc]
    · simp only [run, Result.follow, List.length_append, writes', writes, Nat.add_assoc]

/-- A consumer starting at zero has received exactly the prefix indexed
by its cursor. Rejected attempts contribute nothing to either stream. -/
theorem fifo {storage : Nat → α} {ops : List (Op α)} (obs : Coherent cap (empty storage) ops) :
    let out := run cap (empty storage) ops
    out.delivered = out.accepted.take out.state.read ∧
    out.state.read ≤ out.state.write ∧ out.state.write ≤ out.state.read + cap := by
  obtain ⟨rest, valid, eq, reads, _⟩ := run_sound (empty_valid _) obs
  simp only [List.nil_append, show (empty storage).read = 0 from rfl, Nat.zero_add] at eq reads ⊢
  have count := valid.count
  have bound := valid.capacity
  refine ⟨?_, by omega, by omega⟩
  rw [eq, reads, List.take_left]

/- Unsigned counters may wrap independently of the physical ring.
   A caller must justify the logical distance between observations. -/
theorem distance64 (order : i ≤ j) (near : j < i + 2^64) :
    (UInt64.ofNat j - UInt64.ofNat i).toNat = j - i := by
  have bound := Nat.mod_lt i (show 0 < 2^64 by decide)
  have offset : j % 2^64 = (i % 2^64 + (j - i)) % 2^64 := by
    rw [Nat.mod_add_mod, show i + (j - i) = j by omega]
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', offset]
  by_cases small : i % 2^64 + (j - i) < 2^64
  · rw [Nat.mod_eq_of_lt small,
        show 2^64 - i % 2^64 + (i % 2^64 + (j - i)) = 2^64 + (j - i) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have turn := Nat.le_of_not_gt small
    rw [Nat.mod_eq_sub_mod turn,
        Nat.mod_eq_of_lt (show i % 2^64 + (j - i) - 2^64 < 2^64 by omega),
        show 2^64 - i % 2^64 + (i % 2^64 + (j - i) - 2^64) = j - i by omega,
        Nat.mod_eq_of_lt (by omega)]

theorem slot64 (fits : cap < 2^64) (period : cap ∣ 2^64) (k : Nat) :
    (UInt64.ofNat k % UInt64.ofNat cap).toNat = k % cap := by
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt fits, Nat.mod_mod_of_dvd _ period]

theorem push_guard64 (fits : cap < 2^64) (order : released ≤ s.write)
    (window : s.write ≤ released + cap) :
    UInt64.ofNat s.write - UInt64.ofNat released < UInt64.ofNat cap ↔
      s.write < released + cap := by
  rw [UInt64.lt_iff_toNat_lt, distance64 order (by omega), UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt fits]
  omega

theorem pop_guard64 (order : s.read ≤ published) (window : published < s.read + 2^64) :
    UInt64.ofNat published - UInt64.ofNat s.read ≠ 0 ↔ s.read < published := by
  rw [Ne, ← UInt64.toNat_inj, distance64 order window, UInt64.toNat_zero]
  omega

end CLean.Channel
