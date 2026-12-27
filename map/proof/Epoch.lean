namespace Epoch

-- Extracted from the individual SC samples in scan and the branch that
-- unlinks and frees a retired generation in cm_collect. The C loop has
-- exactly 256 iterations. These definitions also describe list prefixes.
def step (low stamp : Nat) : Nat :=
  if stamp ≠ 0 ∧ stamp < low then stamp else low

def floorStamp (samples : List Nat) : Nat :=
  samples.foldl step 18446744073709551615

def eligible (retired : Nat) (samples : List Nat) : Prop :=
  retired < floorStamp samples

end Epoch

namespace Epoch
open CM Project CL LF

-- Layout of this provider. The old 16-byte header leaves the same maximum
-- whole cell count as the 24-byte header on this particular 64-bit ABI.
theorem layout {n : Nat} (width : WidthOK n) :
    0 < 16512 + 128*n ∧ 16512 + 128*n ≤ maxWord ∧ (16512 + 128*n) % 64 = 0 ∧
    (∀ j < 256, 128 + j*64 + 64 ≤ 16512) ∧
    (∀ i < n, 16512 + i*128 + 128 ≤ 16512 + 128*n) := by
  have hi := width.2.1
  unfold maxWord
  refine ⟨by omega,by omega,?_,fun j hj => by omega,fun i hi => by omega⟩
  rw [Nat.add_mod,Nat.mul_mod]; simp

def limit := (maxWord - 24) / 16
theorem allocation (cap : Nat) :
    ((limit - 1) / 2 = maxOld) ∧ (cap ≤ maxOld ↔ 24 + 16 * nextSize cap ≤ maxWord) := by
  refine ⟨by decide,?_⟩
  unfold maxOld maxWord nextSize
  split <;> omega

variable {n : Nat} (w : World n)

-- Logical publication events and later clock bumps need not coincide.
-- The first publication from a null root does not retire anything.
def publications (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if w.cap i t = w.cap i (t+1) then publications i t else publications i t + 1

theorem size_step (i t : Nat) :
    w.cap i (t+1) = w.cap i t ∨
    (w.cap i (t+1) = nextSize (w.cap i t) ∧ w.cap i t ≤ maxOld) := by
  unfold World.cap
  generalize h : w.tables t = b
  generalize g : w.tables (t+1) = c
  have tick := w.step t
  rw [h,g] at tick
  generalize w.op t = action at tick
  cases tick with
  | idle => exact .inl rfl
  | @write k v ok grant obj valid pub =>
    by_cases eq : i = k%n
    · subst i
      simp only [CM.set,if_true]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact .inl rfl
      | grow _ _ small _ _ size => exact .inr ⟨size,small⟩
    · simp [CM.set,eq]

theorem capacity (i t : Nat) :
    (publications w i t = 0 ∧ w.cap i t = 0 ∨
     0 < publications w i t ∧ w.cap i t + 1 = 8 * 2 ^ publications w i t) ∧
    w.cap i t ≤ limit := by
  induction t with
  | zero =>
    have z : w.cap i 0 = 0 := by rw [World.cap,w.init]; rfl
    exact ⟨.inl ⟨rfl,z⟩,by omega⟩
  | succ t ih =>
    rw [publications]
    rcases size_step w i t with same|⟨size,small⟩
    · rw [same,if_pos rfl]; exact ih
    have bound := (allocation _).2.mp small
    have ne : w.cap i t ≠ w.cap i (t+1) := by unfold nextSize at size; split at size <;> omega
    rw [if_neg ne,size]
    refine ⟨.inr ⟨by omega,?_⟩,by unfold limit; omega⟩
    rcases ih.1 with ⟨z,empty⟩|⟨nz,val⟩
    · rw [z,empty]; decide
    · have pos : 0 < w.cap i t := by
        have h := Nat.two_pow_pos (publications w i t)
        omega
      rw [nextSize, if_neg (Nat.ne_of_gt pos),Nat.pow_succ]; omega

theorem bounded (i t : Nat) : publications w i t ≤ 56 := by
  obtain ⟨cases_,hi⟩ := capacity w i t
  rcases cases_ with z|⟨_,eq⟩
  · omega
  apply Nat.le_of_not_gt
  intro big
  have h : 2^57 ≤ 2^(publications w i t) :=
    Nat.pow_le_pow_right (by decide) big
  unfold limit maxWord at hi
  omega

-- Count each shard's fetch_add events in the SC prefix. A completed
-- increment consumes a distinct noninitial publication on that shard.
structure Meter (w : World n) where
  count : Nat → Nat → Nat
  ordered : ∀ i a b, a ≤ b → count i a ≤ count i b
  charged : ∀ i t, count i t ≤ publications w i t - 1

variable {w} (m : Meter w)

def ticks (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => ticks t j + m.count j t

def clock (t : Nat) := 1 + ticks m t n

theorem tick_bounds (t u j : Nat) (le : t ≤ u) :
    ticks m t j ≤ ticks m u j ∧ ticks m u j ≤ 55*j := by
  induction j with
  | zero => simp [ticks]
  | succ j ih =>
    rw [ticks,ticks]
    have h := m.ordered j t u le
    have g := m.charged j u
    have b := bounded w j u
    omega

theorem no_wrap (width : WidthOK n) {t u : Nat} (le : t ≤ u) :
    0 < clock m t ∧ clock m t ≤ clock m u ∧ clock m u ≤ 14081 ∧ clock m u < maxWord := by
  have hi := width.2.1
  have b := tick_bounds m t u n le
  unfold clock maxWord
  omega

end Epoch

namespace Epoch
open CM CL LF

-- These equivalences use the guard scan extracted from the C loop.
theorem fold_iff (r a : Nat) (xs : List Nat) :
    r < xs.foldl step a ↔ r < a ∧ ∀ x ∈ xs, x = 0 ∨ r < x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.forall_mem_cons]
    unfold step
    split <;> constructor
    all_goals
      intro h
      first
      | exact ⟨by omega, by omega,h.2⟩
      | exact ⟨by omega,h.2.2⟩

theorem eligible_iff (r : Nat) (xs : List Nat) :
    eligible r xs ↔ r < maxWord ∧ ∀ x ∈ xs, x = 0 ∨ r < x := fold_iff _ _ _

theorem blocks_equal (r : Nat) (pos : 0 < r) {xs : List Nat} (mem : r ∈ xs) :
    ¬ eligible r xs := by
  intro e
  have h := ((eligible_iff _ _).mp e).2 _ mem
  omega

-- A successful zero-to-stamp CAS and a release to zero are the only
-- possible changes of a slot. A failed CAS leaves the state unchanged.
abbrev Slot := Fin 256
structure Bus where
  atCut : Slot → Nat → Nat
  change : ∀ j t, atCut j t = 0 ∨ atCut j (t+1) = 0 ∨ atCut j (t+1) = atCut j t

variable {n : Nat} {w : World n} {m : Meter w} {bus : Bus}

-- Read the clock, possibly wait, then install the value. The protected
-- interval starts with the successful CAS. There is no token before it.
structure Ticket (m : Meter w) (bus : Bus) where
  slot : Slot
  load : Nat
  pin : Nat
  sampled : load ≤ pin
  empty : bus.atCut slot pin = 0
  claimed : bus.atCut slot (pin+1) = clock m load

def Ticket.held (p : Ticket m bus) (root last : Nat) : Prop :=
  p.pin < root ∧ root ≤ last ∧ ∀ t, p.pin < t → t ≤ last → bus.atCut p.slot t ≠ 0

theorem Ticket.stable {p : Ticket m bus} {root last t : Nat} (h : p.held root last)
    (left : p.pin < t) (right : t ≤ last) :
    bus.atCut p.slot t = clock m p.load := by
  change p.pin + 1 ≤ t at left
  induction left with
  | refl => exact p.claimed
  | @step s le ih =>
    have a := h.2.2 s le (by omega)
    have b := h.2.2 (s+1) (Nat.le.step le) right
    exact (((bus.change p.slot s).resolve_left a).resolve_left b).trans (ih (by omega))

-- A sweep has a separate cut for each sample. We do not assume that
-- all the returned stamps coexisted. Even the order of slots is immaterial.
structure Scan (bus : Bus) (before : Nat) where
  time : Slot → Nat
  done : ∀ j, time j ≤ before

def Scan.values {t : Nat} (s : Scan bus t) : List Nat :=
  List.ofFn (fun j => bus.atCut j (s.time j))

theorem Scan.contains {t : Nat} (s : Scan bus t) (j : Slot) :
    bus.atCut j (s.time j) ∈ s.values := List.mem_ofFn.mpr ⟨j,rfl⟩

theorem Scan.exact {t r : Nat} (s : Scan bus t) (small : r < maxWord) :
    eligible r s.values ↔ ∀ j, bus.atCut j (s.time j) = 0 ∨ r < bus.atCut j (s.time j) := by
  rw [eligible_iff]
  refine ⟨fun h j => h.2 _ (s.contains j),fun h => ⟨small,?_⟩⟩
  intro x mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact h j

-- Shard-local allocation identity is capacity, strictly increasing on
-- replacement. The replacement occurs at swap -> swap+1. The later
-- fetch_add may be delayed and other shards can advance the clock first.
structure Old where
  cap : Nat
  swap : Nat
  bump : Nat
  deriving DecidableEq

def Old.valid (g : Old) (w : World n) (i : Nat) :=
  0 < g.cap ∧ w.cap i g.swap = g.cap ∧ g.cap < w.cap i (g.swap+1) ∧ g.swap < g.bump

def Old.tag (g : Old) (m : Meter w) := clock m g.bump

theorem Old.captured {g : Old} {i root : Nat} (ok : g.valid w i) (eq : w.cap i root = g.cap) :
    root ≤ g.swap := by
  apply Nat.le_of_not_gt
  intro big
  have later : w.cap i (g.swap+1) ≤ w.cap i root := (w.advances i big).larger
  have := ok.2.2.1
  omega

-- If the reader can still dereference this generation, the sample for
-- its slot must observe its own stamp, at most the retirement stamp.
theorem protect {i root last t : Nat} {g : Old} {p : Ticket m bus}
    (ok : g.valid w i) (eq : w.cap i root = g.cap) (held : p.held root last)
    (s : Scan bus t) (after : ∀ j, g.bump < s.time j) (now : t ≤ last) :
    ¬ eligible (g.tag m) s.values := by
  have captured := Old.captured ok eq
  have earlier : p.load ≤ g.bump :=
    Nat.le_trans p.sampled (by have := held.1; have := ok.2.2.2; omega)
  have stable := Ticket.stable held
    (show p.pin < s.time p.slot by
      have := held.1; have := ok.2.2.2; have := after p.slot; omega)
    (Nat.le_trans (s.done _) now)
  have seen := s.contains p.slot
  rw [stable] at seen
  intro e
  have bad := ((eligible_iff _ _).mp e).2 _ seen
  have le := (tick_bounds m _ _ n earlier).1
  unfold Old.tag clock at bad
  omega

-- A late announcement that a particular sample misses cannot subsequently
-- capture the old root, irrespective of the sampled clock's age.
theorem late {g : Old} {i root t : Nat} (ok : g.valid w i) {p : Ticket m bus}
    (s : Scan bus t) (after : g.bump < s.time p.slot) (miss : s.time p.slot ≤ p.pin)
    (began : p.pin < root) : g.cap < w.cap i root := by
  have later : g.swap + 1 ≤ root := by have := ok.2.2.2; omega
  exact Nat.lt_of_lt_of_le ok.2.2.1 (w.advances i later).larger

theorem newer {g : Old} {i root : Nat} (ok : g.valid w i) {p : Ticket m bus}
    (high : g.tag m < clock m p.load) (began : p.pin < root) : g.cap < w.cap i root := by
  have later : g.bump < p.load := by
    apply Nat.lt_of_not_ge
    intro le
    have := (tick_bounds m _ _ n le).1
    unfold Old.tag clock at high
    omega
  have order : g.swap+1 ≤ root := by have := ok.2.2.2; have := p.sampled; omega
  exact Nat.lt_of_lt_of_le ok.2.2.1 (w.advances i order).larger

end Epoch

namespace Epoch
open LF CM CL Project

variable {n : Nat} (w : World n)

-- Permanent ghost log of successful allocations. Each capacity belongs
-- to exactly one generation of a particular shard, even with address reuse.
def issued (i : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => if w.cap i t = w.cap i (t+1) then issued i t else w.cap i (t+1) :: issued i t

theorem identities (i t : Nat) :
    (issued w i t).Nodup ∧ (issued w i t).length = publications w i t ∧
    (∀ a ∈ issued w i t, 0 < a ∧ a ≤ w.cap i t) ∧
    (0 < w.cap i t → w.cap i t ∈ issued w i t) := by
  induction t with
  | zero => simp [issued,publications,World.cap,w.init,Obj.empty]
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have larger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, ih.1⟩, by simp [ih.2.1],?_,by simp⟩
    · have := ih.2.2.1 _ h
      omega
    intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · omega
    · have := ih.2.2.1 a old
      omega

theorem was_issued (i : Nat) {a b : Nat} (le : a ≤ b) (pos : 0 < w.cap i a) :
    w.cap i a ∈ issued w i b := by
  induction le with
  | refl => exact (identities w i a).2.2.2 pos
  | step _ ih =>
    rw [issued]
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

def cost (cap : Nat) := 24 + 16*cap
def bytes (xs : List Nat) := (xs.map cost).sum

theorem sum_bytes (i t : Nat) :
    (w.cap i t = 0 ∧ bytes (issued w i t) = 0 ∧ publications w i t = 0) ∨
    (0 < w.cap i t ∧ bytes (issued w i t) + 272 = 2 * cost (w.cap i t) + 8*publications w i t) := by
  induction t with
  | zero => rw [World.cap,w.init]; exact .inl ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have size := ((size_step w i t).resolve_left (Ne.symm eq)).1
    have add : ∀ x xs, bytes (x :: xs) = cost x + bytes xs := by simp [bytes]
    rw [add]
    right
    unfold cost at *
    unfold nextSize at size
    split at size <;> omega

theorem bytes_perm {a b : List Nat} (p : a.Perm b) : bytes a = bytes b := by

  unfold bytes
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

-- The locked list walk keeps exactly the nodes for which the extracted
-- predicate is false. Release order among different sweeps is irrelevant.
structure Book where
  waiting : List Old
  paid : List Old

variable {w} (m : Meter w) (bus : Bus) (i : Nat)

def keep (xs : List Nat) (g : Old) := decide (floorStamp xs ≤ g.tag m)
def sweep (b : Book) (xs : List Nat) : Book :=
  ⟨b.waiting.filter (keep m xs), b.waiting.filter (fun g => !keep m xs g) ++ b.paid⟩
def active (cap : Nat) := if cap = 0 then [] else [cap]
def live (cap : Nat) (b : Book) := active cap ++ b.waiting.map Old.cap
def allCaps (cap : Nat) (b : Book) := live cap b ++ b.paid.map Old.cap

theorem sweep_kept (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).waiting ↔ g ∈ b.waiting ∧ ¬ eligible (g.tag m) xs := by
  simp [sweep,keep,eligible]

theorem sweep_paid (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).paid ↔ (g ∈ b.waiting ∧ eligible (g.tag m) xs) ∨ g ∈ b.paid := by
  simp [sweep,keep,eligible]

theorem sweep_perm (b : Book) (xs : List Nat) (cap : Nat) :
    (allCaps cap (sweep m b xs)).Perm (allCaps cap b) := by
  have both := (List.filter_append_perm (keep m xs) b.waiting).map Old.cap
  rw [List.map_append] at both
  simpa only [allCaps,live,sweep,List.map_append,List.append_assoc] using
    (both.append_right (b.paid.map Old.cap)).append_left (active cap)

-- Even if every sampled slot is busy, one pass removes the entire backlog
-- when all observed tickets postdate each retirement. No progress claim
-- is made if an old ticket lingers or no more passes run.
theorem drained {t : Nat} (width : WidthOK n) (b : Book) (s : Scan bus t)
    (fresh : ∀ g ∈ b.waiting, ∀ j, bus.atCut j (s.time j) = 0 ∨
        g.tag m < bus.atCut j (s.time j)) :
    (sweep m b s.values).waiting = [] ∧ (sweep m b s.values).paid = b.waiting ++ b.paid := by
  have ready : ∀ g ∈ b.waiting, g.tag m < floorStamp s.values := by
    intro g mem
    exact (s.exact (no_wrap m width (Nat.le_refl g.bump)).2.2.2).mpr (fresh g mem)
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro g mem
    simp [keep,Nat.not_le.mpr (ready g mem)]
  · have eq : b.waiting.filter (fun g => !keep m s.values g) = b.waiting := by
      apply List.filter_eq_self.mpr
      intro g mem
      simp [keep,Nat.not_le.mpr (ready g mem)]
    simp [sweep,eq]

-- At replacement, record the future bump cut as a ghost field. No sample
-- for a candidate can precede that bump. A stalled writer may hold the
-- lock indefinitely, in which case this shard simply takes no sweep step.
inductive Ledger : Nat → Book → Prop
  | start : Ledger 0 ⟨[],[]⟩
  | same {t b} (before : Ledger t b) (eq : w.cap i t = w.cap i (t+1)) :
      Ledger (t+1) b
  | first {t b} (before : Ledger t b) (zero : w.cap i t = 0) (pos : 0 < w.cap i (t+1)) :
      Ledger (t+1) b
  | retire {t b bump} (before : Ledger t b) (pos : 0 < w.cap i t)
      (larger : w.cap i t < w.cap i (t+1)) (later : t < bump) :
      Ledger (t+1) ⟨⟨w.cap i t,t,bump⟩ :: b.waiting, b.paid⟩
  | collect {t b} (before : Ledger t b) (s : Scan bus t)
      (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j) :
      Ledger t (sweep m b s.values)

variable {m bus i} {t : Nat} {b : Book}

theorem accounted (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Perm (issued w i t) := by
  induction h with
  | start => rw [World.cap,w.init]; exact List.Perm.refl []
  | same _ eq ih => rw [issued,if_pos eq,← eq]; exact ih
  | @first z b _ zero pos ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,zero,Nat.ne_of_gt pos] using ih.cons (w.cap i (z+1))
  | @retire z b _ _ pos larger _ ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,Nat.ne_of_gt pos,Nat.ne_of_gt (Nat.lt_trans pos larger)]
      using ih.cons (w.cap i (z+1))
  | collect _ s _ ih => exact (sweep_perm m _ _ _).trans ih

theorem retired_valid (h : Ledger m bus i t b) : ∀ g ∈ b.waiting, g.valid w i := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih => exact ih
  | retire _ pos larger later ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨pos,rfl,larger,later⟩
    · exact ih g old
  | collect _ _ _ ih =>
    intro g mem
    exact ih g ((sweep_kept _ _ _ _).mp mem).1

end Epoch

namespace Epoch
open LF CM CL Project

variable {n : Nat} {w : World n} {m : Meter w} {bus : Bus}
variable {i t root last : Nat} {b : Book} {p : Ticket m bus}

-- No admitted map execution is excluded just because it has growth.
-- Deferred collection is always a valid lifetime execution.
theorem realizable (m : Meter w) (bus : Bus) (i t : Nat) :
    ∃ b, Ledger m bus i t b := by
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨b,h⟩ := ih
    by_cases eq : w.cap i t = w.cap i (t+1)
    · exact ⟨_,.same h eq⟩
    have bigger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    by_cases zero : w.cap i t = 0
    · exact ⟨_,.first h zero (by omega)⟩
    exact ⟨_,.retire h (by omega) bigger (Nat.lt_succ_self t)⟩

-- An induction over every sweep in any prefix, including those before
-- the root was observed. Authorized frees always miss the captured block.
theorem never_paid (h : Ledger m bus i t b) (guard : p.held root last) (le : t ≤ last) :
    w.cap i root ∉ b.paid.map Old.cap := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih | retire _ _ _ _ ih => exact ih (by omega)
  | collect before s locked ih =>
    intro mem
    obtain ⟨g,paid,eq⟩ := List.mem_map.mp mem
    rcases (sweep_paid _ _ _ _).mp paid with ⟨wait,free⟩|prev
    · exact protect (retired_valid before g wait) eq.symm guard s (locked g wait) le free
    · exact ih le (List.mem_map.mpr ⟨g,prev,eq⟩)

theorem retained (h : Ledger m bus i t b) (guard : p.held root last)
    (begin_ : root ≤ t) (le : t ≤ last) (nz : 0 < w.cap i root) :
    w.cap i root ∈ live (w.cap i t) b ∧ w.cap i root ∉ b.paid.map Old.cap := by
  have mem := (accounted h).mem_iff.mpr (was_issued w i begin_ nz)
  have safe := never_paid h guard le
  exact ⟨(List.mem_append.mp mem).resolve_right safe,safe⟩

theorem exact_id (h : Ledger m bus i t b) (a : Nat) :
    (live (w.cap i t) b).count a + (b.paid.map Old.cap).count a =
    if a ∈ issued w i t then 1 else 0 := by
  rw [← List.count_append]
  have rec_ := (accounted h).count_eq a
  unfold allCaps at rec_
  rw [rec_]
  by_cases mem : a ∈ issued w i t
  · rw [if_pos mem]
    have low := List.count_pos_iff.mpr mem
    have high := List.nodup_iff_count.mp (identities w i t).1 a
    omega
  · rw [if_neg mem]
    exact List.count_eq_zero_of_not_mem mem

-- Under the owner's final exclusive barrier the destroy loop frees the
-- remaining live list. Its releases together with all prior sweeps are
-- precisely the successful publications, with no duplicate identity.
theorem destroy_exact (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Nodup ∧
    (allCaps (w.cap i t) b).length = publications w i t ∧
    ∀ a ∈ issued w i t, (allCaps (w.cap i t) b).count a = 1 := by
  have ids := identities w i t
  have perm := accounted h
  refine ⟨perm.nodup_iff.mpr ids.1,perm.length_eq.trans ids.2.1,?_⟩
  intro a mem
  simpa [allCaps,mem] using exact_id h a

theorem storage (h : Ledger m bus i t b) :
    bytes (live (w.cap i t) b) ≤ 2 * cost (w.cap i t) + 176 ∧
    (live (w.cap i t) b).length ≤ 56 ∧ b.paid.length ≤ 56 := by
  have total := bytes_perm (accounted h)
  have len := (destroy_exact h).2.1
  have count := bounded w i t
  have sum_ := sum_bytes w i t
  have e : bytes (allCaps (w.cap i t) b) =
      bytes (live (w.cap i t) b) + bytes (b.paid.map Old.cap) := by
    simp [allCaps,bytes]
  simp only [allCaps,List.length_append,List.length_map] at len
  omega

-- If all active samples come from clock loads following each retirement
-- increment, collection finishes in this pass, even with all slots in use.
theorem online (h : Ledger m bus i t b) (width : WidthOK n) (s : Scan bus t)
    (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j)
    (bumped : ∀ g ∈ b.waiting, g.tag m < clock m (g.bump + 1))
    (fresh : ∀ j, bus.atCut j (s.time j) = 0 ∨
      ∃ u, bus.atCut j (s.time j) = clock m u ∧ ∀ g ∈ b.waiting, g.bump < u) :
    Ledger m bus i t ⟨[],b.waiting ++ b.paid⟩ := by
  have done := drained m bus width b s (by
    intro g mem j
    rcases fresh j with zero|⟨u,eq,late⟩
    · exact .inl zero
    · rw [eq]
      exact .inr (Nat.lt_of_lt_of_le (bumped g mem) (no_wrap m width (late g mem)).2.1))
  have result := Ledger.collect h s locked
  have e : sweep m b s.values = ⟨[],b.waiting ++ b.paid⟩ := by
    generalize sweep m b s.values = z at *
    cases z
    simp_all
  rw [e] at result
  exact result

-- Compose the M14 typed probe and public history with the M15 online
-- lifetime at every cut through the final observation, including while
-- stalled between loads. The reply can become visible after unpin.
theorem verified {log : List Event} {calls : World.Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : World.History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : World.OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last)
    (guard : p.held root (root + offset d)) :
    d ≤ w.cap (k%n) root ∧ Linearizable (log ++ [.reply a r]) (w.state last) ∧
    ∀ u book, root ≤ u → u ≤ root + offset d → Ledger m bus (k%n) u book →
      0 < w.cap (k%n) root →
      (live (w.cap (k%n) u) book).count (w.cap (k%n) root) = 1 ∧
      (book.paid.map Old.cap).count (w.cap (k%n) root) = 0 ∧
      bytes (live (w.cap (k%n) u) book) ≤ 2 * cost (w.cap (k%n) u) + 176 := by
  rw [World.read_refinement width] at actual
  have bound := (w.read_point ordered actual).2.2.1
  refine ⟨bound, World.linearizable (World.History.read hist pending began ordered actual finish),?_⟩
  intro u book begin_ le ledger nz
  have safe := (retained ledger guard begin_ le nz).2
  have sum_ := exact_id ledger (w.cap (k%n) root)
  rw [if_pos (was_issued w _ begin_ nz),List.count_eq_zero_of_not_mem safe,Nat.add_zero] at sum_
  exact ⟨sum_,List.count_eq_zero_of_not_mem safe,(storage ledger).1⟩

end Epoch

#print axioms Epoch.layout
#print axioms Epoch.allocation
#print axioms Epoch.size_step
#print axioms Epoch.capacity
#print axioms Epoch.bounded
#print axioms Epoch.tick_bounds
#print axioms Epoch.no_wrap
#print axioms Epoch.fold_iff
#print axioms Epoch.eligible_iff
#print axioms Epoch.blocks_equal
#print axioms Epoch.Ticket.stable
#print axioms Epoch.Scan.contains
#print axioms Epoch.Scan.exact
#print axioms Epoch.Old.captured
#print axioms Epoch.protect
#print axioms Epoch.late
#print axioms Epoch.newer
#print axioms Epoch.identities
#print axioms Epoch.was_issued
#print axioms Epoch.sum_bytes
#print axioms Epoch.bytes_perm
#print axioms Epoch.sweep_kept
#print axioms Epoch.sweep_paid
#print axioms Epoch.sweep_perm
#print axioms Epoch.drained
#print axioms Epoch.accounted
#print axioms Epoch.retired_valid
#print axioms Epoch.realizable
#print axioms Epoch.never_paid
#print axioms Epoch.retained
#print axioms Epoch.exact_id
#print axioms Epoch.destroy_exact
#print axioms Epoch.storage
#print axioms Epoch.online
#print axioms Epoch.verified
