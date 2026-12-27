import Channel

/-!
Two-thread release/acquire execution graphs for a bounded SPSC ring.
Each side has a single writer. Index successful operations from zero.
An observation records *which store* was read, even if a 64-bit cursor
has already wrapped. Rejected operations have no payload access and are
erased. Their presence cannot reverse a retained sequenced-before edge.
-/
namespace CLean.ReleaseAcquire

structure Orders where
  producerAcquire : Bool
  producerRelease : Bool
  consumerAcquire : Bool
  consumerRelease : Bool
  deriving DecidableEq, Repr

def synchronized : Orders := ⟨true,true,true,true⟩

structure History where
  start : Nat
  writes : Nat
  reads : Nat
  /-- Cursor observed by the producer. Zero denotes initialization. -/
  released : Nat → Nat
  /-- Cursor observed by the consumer. Zero denotes initialization. -/
  published : Nat → Nat

def History.counter (h : History) (i : Nat) := UInt64.ofNat (h.start + i)

inductive Thread where
  | producer | consumer
  deriving DecidableEq, Repr

inductive Phase where
  | observe | access | retire
  deriving DecidableEq, Repr

def Phase.rank : Phase → Nat
  | .observe => 0
  | .access => 1
  | .retire => 2

structure Event where
  thread : Thread
  op : Nat
  phase : Phase
  deriving DecidableEq, Repr

def write (i : Nat) : Event := ⟨.producer,i,.access⟩
def read (i : Nat) : Event := ⟨.consumer,i,.access⟩

def History.count (h : History) : Thread → Nat
  | .producer => h.writes
  | .consumer => h.reads

/-- Strict sequenced-before, synchronizes-with on the actual store read,
    and transitivity. No inter-thread edge is introduced by slot equality,
    the guard, a relaxed observation, or a simple wall-clock ordering. -/
inductive HB (o : Orders) (h : History) : Event → Event → Prop where
  | sb {side i j a b} (live : j < h.count side)
      (before : i < j ∨ (i = j ∧ a.rank < b.rank)) :
      HB o h ⟨side,i,a⟩ ⟨side,j,b⟩
  | publish {i j} (rel : o.producerRelease = true) (acq : o.consumerAcquire = true)
      (live : i < h.writes) (load : j < h.reads) (rf : h.published j = i+1) :
      HB o h ⟨.producer,i,.retire⟩ ⟨.consumer,j,.observe⟩
  | reuse {i j} (rel : o.consumerRelease = true) (acq : o.producerAcquire = true)
      (live : j < h.reads) (load : i < h.writes) (rf : h.released i = j+1) :
      HB o h ⟨.consumer,j,.retire⟩ ⟨.producer,i,.observe⟩
  | trans {a b c} : HB o h a b → HB o h b c → HB o h a c

/-- Restrict possible graphs by the sequence of stores on each atomic,
    same-thread read-read coherence and acyclicity. -/
structure Coherent (o : Orders) (h : History) : Prop where
  seenReads : ∀ i, i < h.writes → h.released i ≤ h.reads
  seenWrites : ∀ j, j < h.reads → h.published j ≤ h.writes
  readMonotone : ∀ i, i+1 < h.writes → h.released i ≤ h.released (i+1)
  writeMonotone : ∀ j, j+1 < h.reads → h.published j ≤ h.published (j+1)
  acyclic : ∀ e, ¬ HB o h e e

/-- The guards on the *machine* words, before deriving any logical window.
    Each retained operation advanced its own cursor by one. -/
structure Passed (cap : Nat) (h : History) : Prop where
  push : ∀ i, i < h.writes → h.counter i - h.counter (h.released i) < UInt64.ofNat cap
  pop : ∀ j, j < h.reads → h.counter (h.published j) - h.counter j ≠ 0

variable {o : Orders} {h : History} {cap i j : Nat}

theorem Coherent.published (c : Coherent synchronized h)
    (r : j < h.reads) (earlier : i < h.published j) :
    HB synchronized h (write i) (read j) := by
  have source := c.seenWrites j r
  cases eq : h.published j with
  | zero => omega
  | succ n =>
    have sw := HB.publish (o := synchronized) rfl rfl (by omega) r eq
    exact .trans (.sb (by change n < h.writes; omega)
      (by change i < n ∨ i = n ∧ 1 < 2; omega))
      (.trans sw (.sb r (.inr ⟨rfl,by decide⟩)))

theorem Coherent.released (c : Coherent synchronized h)
    (w : i < h.writes) (earlier : j < h.released i) :
    HB synchronized h (read j) (write i) := by
  have source := c.seenReads i w
  cases eq : h.released i with
  | zero => omega
  | succ n =>
    have sw := HB.reuse (o := synchronized) rfl rfl (by omega) w eq
    exact .trans (.sb (by change n < h.reads; omega)
      (by change j < n ∨ j = n ∧ 1 < 2; omega))
      (.trans sw (.sb w (.inr ⟨rfl,by decide⟩)))

/-- Even after wrapping, a consumer seeing a nonempty queue observed at
    least one more publication than the number of earlier deliveries. -/
theorem Passed.ready (p : Passed cap h) (c : Coherent o h) (r : j < h.reads) :
    j < h.published j := by
  induction j with
  | zero =>
    have ne := p.pop 0 r
    apply Nat.lt_of_not_ge; intro eq
    rw [show h.published 0 = 0 by omega,UInt64.sub_self] at ne
    contradiction
  | succ j ih =>
    have enough := ih (by omega)
    have mono := c.writeMonotone j r
    have ne := p.pop (j+1) r
    apply Nat.lt_of_not_ge; intro eq
    rw [show h.published (j+1) = j+1 by omega,UInt64.sub_self] at ne
    contradiction

/-- A writer cannot lap a stale read observation. At equality the
    unsigned difference is exactly capacity, so the guard must fail. -/
theorem Passed.space (p : Passed cap h) (c : Coherent o h) (fits : cap < 2^64)
    (w : i < h.writes) : i < h.released i + cap := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have le : i ≤ h.released i + cap := by
      cases i with
      | zero => omega
      | succ i =>
        have prev := ih i (by omega) (by omega)
        have mono := c.readMonotone i w
        omega
    apply Nat.lt_of_not_ge; intro fail
    have exactDiff := Channel.distance64 (i := h.start + h.released i) (j := h.start + i)
      (by omega) (by omega)
    have guard := p.push i w
    rw [UInt64.lt_iff_toNat_lt,History.counter,History.counter,exactDiff,
        UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits] at guard
    omega

structure Execution (cap : Nat) (h : History) : Prop where
  positive : 0 < cap
  fits : cap < 2^64
  period : cap ∣ 2^64
  coherent : Coherent synchronized h
  passed : Passed cap h

namespace Execution

variable (e : Execution cap h)

include e

theorem producerWindow (w : i < h.writes) :
    h.released i ≤ i ∧ i < h.released i + cap := by
  refine ⟨?_,e.passed.space e.coherent e.fits w⟩
  apply Nat.le_of_not_gt
  intro future
  have live := Nat.lt_of_lt_of_le future (e.coherent.seenReads i w)
  have pub := e.passed.ready e.coherent live
  exact e.coherent.acyclic _ (.trans (e.coherent.published live pub)
    (e.coherent.released w future))

theorem consumerWindow (r : j < h.reads) :
    j < h.published j ∧ h.published j ≤ j + cap := by
  refine ⟨e.passed.ready e.coherent r,?_⟩
  apply Nat.le_of_not_gt
  intro future
  have live := Nat.lt_of_lt_of_le future (e.coherent.seenWrites j r)
  have space := e.passed.space e.coherent e.fits live
  exact e.coherent.acyclic _ (.trans (e.coherent.published r future)
    (e.coherent.released live (by omega)))

/-- Capacity and FIFO cursor order hold for every such finite history. -/
theorem occupancy : h.reads ≤ h.writes ∧ h.writes ≤ h.reads + cap := by
  constructor
  · apply Nat.le_of_not_gt
    intro bad
    exact (Nat.not_lt_of_ge (e.coherent.seenWrites _ bad)) (e.consumerWindow bad).1
  · apply Nat.le_of_not_gt
    intro bad
    have space := (e.producerWindow bad).2
    have used := e.coherent.seenReads _ bad
    omega

theorem initialized (r : j < h.reads) :
    j < h.writes ∧ HB synchronized h (write j) (read j) :=
  ⟨Nat.lt_of_lt_of_le r e.occupancy.1, e.coherent.published r (e.consumerWindow r).1⟩

/-- For every producer/consumer pair touching the same physical address,
    the earlier access happens before the later access. The two cases
    use opposite release/acquire directions. -/
theorem conflict (w : i < h.writes) (r : j < h.reads)
    (same : (h.start + i) % cap = (h.start + j) % cap) :
    (i ≤ j ∧ HB synchronized h (write i) (read j)) ∨
    (j < i ∧ HB synchronized h (read j) (write i)) := by
  by_cases prior : i ≤ j
  · exact .inl ⟨prior,e.coherent.published r (Nat.lt_of_le_of_lt prior (e.consumerWindow r).1)⟩
  · have later : j < i := by omega
    have lap : j + cap ≤ i := by
      apply Nat.le_of_not_gt
      intro near
      exact (Channel.separate (cap := cap) (i := h.start+j) (j := h.start+i)
        (by omega) (by omega)) same.symm
    have space := (e.producerWindow w).2
    exact .inr ⟨later,e.coherent.released w (by omega)⟩

theorem racesExcluded (w : i < h.writes) (r : j < h.reads)
    (same : h.counter i % UInt64.ofNat cap = h.counter j % UInt64.ofNat cap) :
    HB synchronized h (write i) (read j) ∨ HB synchronized h (read j) (write i) := by
  have eq := congrArg UInt64.toNat same
  rw [History.counter,History.counter,Channel.slot64 e.fits e.period,
      Channel.slot64 e.fits e.period] at eq
  exact (e.conflict w r eq).imp (·.2) (·.2)

end Execution

/-- A visible non-atomic side effect precedes the read at that address,
    with no intervening write at the same address in happens-before. -/
structure Visible (cap : Nat) (h : History) (i j : Nat) : Prop where
  live : i < h.writes
  address : (h.start + i) % cap = (h.start + j) % cap
  before : HB synchronized h (write i) (read j)
  last : ∀ k, k < h.writes → (h.start + k) % cap = (h.start + j) % cap →
    HB synchronized h (write i) (write k) → HB synchronized h (write k) (read j) → False

theorem Execution.visible (e : Execution cap h) (r : j < h.reads) :
    Visible cap h i j ↔ i = j := by
  obtain ⟨live,pub⟩ := e.initialized r
  constructor
  · intro v
    rcases e.conflict v.live r v.address with ⟨ij,_⟩ | ⟨_,after⟩
    · rcases Nat.eq_or_lt_of_le ij with eq | lt
      · exact eq
      · exact False.elim (v.last j live rfl (.sb live (.inl lt)) pub)
    · exact False.elim (e.coherent.acyclic _ (.trans v.before after))
  · rintro rfl
    refine ⟨live,rfl,pub,?_⟩
    intro k active same before after
    rcases e.conflict active r same with ⟨ki,_⟩ | ⟨_,later⟩
    · rcases Nat.eq_or_lt_of_le ki with eq | lt
      · subst k; exact e.coherent.acyclic _ before
      · exact e.coherent.acyclic _ (.trans before (.sb live (.inl lt)))
    · exact e.coherent.acyclic _ (.trans after later)

/-- If a non-atomic payload read observes a visible write, every
    successful delivery returns exactly the value sent at its position. -/
theorem Execution.fifo {α : Type u} (e : Execution cap h) (sent received : Nat → α)
    (observed : ∀ j, j < h.reads → ∃ i, Visible cap h i j ∧ received j = sent i) :
    ∀ j, j < h.reads → received j = sent j := by
  intro j r
  obtain ⟨i,visible,value⟩ := observed j r
  exact (e.visible r).mp visible ▸ value

/-- A publication handoff requires both ends. If either endpoint is
    relaxed, no path in this graph can order a write before a read. -/
theorem noPublication (off : o.producerRelease = false ∨ o.consumerAcquire = false) :
    ¬ HB o h (write i) (read j) := by
  have stay {a b : Event} (path : HB o h a b) :
      a.thread = .producer → b.thread = .producer := by
    induction path with
    | sb => exact id
    | publish rel acq => simp [rel,acq] at off
    | reuse => intro h; contradiction
    | trans _ _ l r => exact fun start => r (l start)
  exact fun path => by cases stay path rfl

/-- The independent handoff in the opposite direction protects reuse. -/
theorem noReuse (off : o.consumerRelease = false ∨ o.producerAcquire = false) :
    ¬ HB o h (read j) (write i) := by
  have stay {a b : Event} (path : HB o h a b) :
      a.thread = .consumer → b.thread = .consumer := by
    induction path with
    | sb => exact id
    | publish => intro h; contradiction
    | reuse rel acq => simp [rel,acq] at off
    | trans _ _ l r => exact fun start => r (l start)
  exact fun path => by cases stay path rfl

end CLean.ReleaseAcquire
