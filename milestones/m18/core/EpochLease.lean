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
