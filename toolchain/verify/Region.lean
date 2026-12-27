import Std

/-!
Checked ownership of a reusable allocation. An active handle names exactly
one interval between consecutive cuts. All operations consume the current
state and return a new state on success. A zero-sized array denotes a vacant
slot. The generation advances on allocation and never wraps.
-/
namespace CLean.Region

structure Block (α : Type u) where
  slot : Nat
  generation : Nat
  cells : Array α
  cuts : List Nat
  deriving DecidableEq

structure Handle where
  slot : Nat
  generation : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

variable {α : Type u} {b b' : Block α} {s t : Handle} {i j n : Nat} {v : α}

def empty (slot : Nat) : Block α := ⟨slot, 0, #[], []⟩

def boundary (b : Block α) (k : Nat) : Prop :=
  k = 0 ∨ k = b.cells.size ∨ k ∈ b.cuts

def owns (b : Block α) (s : Handle) : Prop :=
  s.generation = b.generation ∧ s.lo < s.hi ∧ s.hi ≤ b.cells.size ∧
  boundary b s.lo ∧ boundary b s.hi ∧ s.slot = b.slot ∧
  ∀ k ∈ b.cuts, ¬(s.lo < k ∧ k < s.hi)

instance (b : Block α) (s : Handle) : Decidable (owns b s) := by
  unfold owns boundary
  infer_instance

def disjoint (s t : Handle) : Prop := s.hi ≤ t.lo ∨ t.hi ≤ s.lo

theorem outside {k : Nat} (h : owns b s) (bound : boundary b k) :
    k ≤ s.lo ∨ s.hi ≤ k := by
  obtain ⟨_, _, _, _, _, _, clear⟩ := h
  rcases bound with rfl | rfl | cut
  · omega
  · omega
  · have := clear k cut
    omega

/-- Distinct active handles cannot name the same cell. -/
theorem separate (hs : owns b s) (ht : owns b t) (diff : s ≠ t) : disjoint s t := by
  have a := outside hs ht.2.2.2.1
  have c := outside hs ht.2.2.2.2.1
  have d := outside ht hs.2.2.2.1
  have e := outside ht hs.2.2.2.2.1
  obtain ⟨gs, ps, _⟩ := hs
  obtain ⟨gt, pt, _⟩ := ht
  unfold disjoint
  apply Classical.byContradiction
  intro overlap
  apply diff
  cases s
  cases t
  simp only [Handle.mk.injEq]
  simp only at *
  omega

def allocate (b : Block α) (n : Nat) (v : α) : Option (Block α × Handle) :=
  if b.cells.size = 0 ∧ 0 < n then
    some (⟨b.slot, b.generation+1, Array.replicate n v, []⟩, ⟨b.slot, b.generation+1, 0, n⟩)
  else none

theorem allocated (ok : allocate b n v = some (b',s)) :
    owns b' s ∧ s.lo = 0 ∧ s.hi = n ∧ b'.cells.size = n ∧
    b'.generation = b.generation+1 ∧ ∀ k (h : k < b'.cells.size), b'.cells[k] = v := by
  unfold allocate at ok
  split at ok
  · next pos =>
      cases ok
      simp [owns, boundary, pos.2]
  · contradiction

theorem busy (h : owns b s) (n : Nat) (v : α) : allocate b n v = none := by
  obtain ⟨_, _, _, _⟩ := h
  simp [allocate, show b.cells.size ≠ 0 by omega]

def access (b : Block α) (s : Handle) (i : Nat) : Prop := owns b s ∧ s.lo + i < s.hi

instance (b : Block α) (s : Handle) (i : Nat) : Decidable (access b s i) := by
  unfold access
  infer_instance

theorem bounded (h : access b s i) : s.lo + i < b.cells.size :=
  Nat.lt_of_lt_of_le h.2 h.1.2.2.1

def read (b : Block α) (s : Handle) (i : Nat) : Option α :=
  if h : access b s i then some (b.cells[s.lo + i]'(bounded h)) else none

def updated (h : access b s i) (v : α) : Block α :=
  {b with cells := b.cells.set (s.lo+i) v (bounded h)}

def write (b : Block α) (s : Handle) (i : Nat) (v : α) : Option (Block α) :=
  if h : access b s i then some (updated h v) else none

theorem read_iff : (read b s i).isSome = true ↔ access b s i := by
  unfold read
  split <;> simp_all

theorem write_iff : (write b s i v).isSome = true ↔ access b s i := by
  unfold write
  split <;> simp_all

theorem reject_access (h : ¬access b s i) (v : α) :
    read b s i = none ∧ write b s i v = none := by
  simp [read, write, h]

theorem past_end (h : s.hi - s.lo ≤ i) (b : Block α) (v : α) :
    read b s i = none ∧ write b s i v = none :=
  reject_access (by unfold access; omega) v

theorem access_updated (h : access b s i) (v : α) :
    access (updated h v) t j ↔ access b t j := by
  simp [access, owns, boundary, updated]

theorem read_after_write (ok : write b s i v = some b') : read b' s i = some v := by
  unfold write at ok
  split at ok
  · next h =>
      cases ok
      have a : access (updated h v) s i := (access_updated h v).mpr h
      rw [read, dif_pos a]
      simp [updated]
  · contradiction

/-- Every other address retains its value, including rejected reads. -/
theorem frame (ok : write b s i v = some b') (diff : s.lo+i ≠ t.lo+j) :
    read b' t j = read b t j := by
  unfold write at ok
  split at ok
  · next h =>
      cases ok
      by_cases a : access b t j
      · rw [read, dif_pos ((access_updated h v).mpr a), read, dif_pos a]
        exact congrArg some (Array.getElem_set_ne (v := v) (bounded h) (bounded a) diff)
      · rw [read, dif_neg (mt (access_updated h v).mp a), read, dif_neg a]
  · contradiction

theorem other_owner (ok : write b s i v = some b') (ht : owns b t) (diff : s ≠ t) (j : Nat) :
    read b' t j = read b t j := by
  have h := write_iff.mp (show (write b s i v).isSome = true by rw [ok]; rfl)
  have d := separate h.1 ht diff
  by_cases a : access b t j
  · apply frame ok
    have := h.2
    have := a.2
    unfold disjoint at d
    omega
  · unfold write at ok
    split at ok
    · next hs =>
        cases ok
        rw [read, dif_neg (mt (access_updated hs v).mp a), read, dif_neg a]
    · contradiction

def insertCut (b : Block α) (k : Nat) : Block α := {b with cuts := k :: b.cuts}
def removeCut (b : Block α) (k : Nat) : Block α := {b with cuts := b.cuts.filter (· != k)}

/-- Split at a relative offset, strictly inside the source interval. -/
def splitAt (b : Block α) (s : Handle) (n : Nat) : Option (Block α × Handle × Handle) :=
  let k := s.lo + n
  if owns b s ∧ s.lo < k ∧ k < s.hi then
    some (insertCut b k, {s with hi := k}, {s with lo := k})
  else none

/-- Only active, ordered, adjacent handles can be merged. -/
def join (b : Block α) (s t : Handle) : Option (Block α × Handle) :=
  if owns b s ∧ owns b t ∧ s.hi = t.lo then
    some (removeCut b s.hi, {s with hi := t.hi})
  else none

variable {k : Nat} {l r : Handle}

theorem keep_boundary (h : boundary b i) : boundary (insertCut b k) i := by
  simp [boundary, insertCut] at *
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

theorem children (h : owns b s) (lo : s.lo < k) (hi : k < s.hi) :
    owns (insertCut b k) {s with hi := k} ∧ owns (insertCut b k) {s with lo := k} := by
  obtain ⟨gen, _, size, left, right, slot, clear⟩ := h
  have mid : boundary (insertCut b k) k := by simp [boundary, insertCut]
  refine ⟨⟨gen, lo, Nat.le_trans (Nat.le_of_lt hi) size, keep_boundary left, mid, slot, ?_⟩,
          ⟨gen, hi, size, mid, keep_boundary right, slot, ?_⟩⟩
  · intro x hx
    change ¬(s.lo < x ∧ x < k)
    rcases List.mem_cons.mp hx with rfl | mem
    · omega
    · have := clear x mem
      omega
  · intro x hx
    change ¬(k < x ∧ x < s.hi)
    rcases List.mem_cons.mp hx with rfl | mem
    · omega
    · have := clear x mem
      omega

theorem split_valid (ok : splitAt b s n = some (b',l,r)) :
    owns b' l ∧ owns b' r ∧ disjoint l r ∧ ¬owns b' s ∧
    l.lo = s.lo ∧ l.hi = r.lo ∧ r.hi = s.hi ∧ b'.cells = b.cells := by
  unfold splitAt at ok
  dsimp only at ok
  split at ok
  · next h =>
      cases ok
      obtain ⟨hs,lo,hi⟩ := h
      have ch := children hs lo hi
      refine ⟨ch.1, ch.2, .inl (Nat.le_refl _), ?_, rfl, rfl, rfl, rfl⟩
      intro parent
      exact parent.2.2.2.2.2.2 _ List.mem_cons_self ⟨lo,hi⟩
  · contradiction

theorem keep_other_boundary (h : boundary b i) (diff : i ≠ k) :
    boundary (removeCut b k) i := by
  simp [boundary, removeCut, diff] at *
  exact h

theorem joined (ok : join b s t = some (b',r)) :
    owns b' r ∧ r.lo = s.lo ∧ r.hi = t.hi ∧
    ¬owns b' s ∧ ¬owns b' t ∧ b'.cells = b.cells := by
  unfold join at ok
  split at ok
  · next h =>
      cases ok
      obtain ⟨⟨gen, sl, _, left, _, slot, clearS⟩, ⟨_, tl, size, _, right, _, clearT⟩, eq⟩ := h
      have gone : ¬boundary (removeCut b s.hi) s.hi := by
        simp [boundary, removeCut]
        omega
      refine ⟨⟨gen, show s.lo < t.hi by omega, size, keep_other_boundary left (show s.lo ≠ s.hi by omega),
          keep_other_boundary right (show t.hi ≠ s.hi by omega), slot, ?_⟩, rfl, rfl,
          fun hs => gone hs.2.2.2.2.1, ?_, rfl⟩
      · intro x hx
        change ¬(s.lo < x ∧ x < t.hi)
        simp [removeCut] at hx
        have := clearS x hx.1
        have := clearT x hx.1
        omega
      · intro ht
        exact gone (eq.symm ▸ ht.2.2.2.1)
  · contradiction

/-- A split followed by a join restores both the handle and exact state. -/
theorem rejoin (ok : splitAt b s n = some (b',l,r)) : join b' l r = some (b,s) := by
  have valid := split_valid ok
  rw [join, if_pos ⟨valid.1, valid.2.1, valid.2.2.2.2.2.1⟩]
  unfold splitAt at ok
  dsimp only at ok
  split at ok
  · next h =>
      cases ok
      have clear := h.1.2.2.2.2.2.2
      have deleted : b.cuts.filter (· != s.lo+n) = b.cuts := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [bne_iff_ne]
        rintro rfl
        exact clear _ hx h.2
      simp [removeCut, insertCut, deleted]
  · contradiction

theorem split_frame (ok : splitAt b s n = some (b',l,r)) (ht : owns b t) (diff : s ≠ t) :
    owns b' t := by
  unfold splitAt at ok
  dsimp only at ok
  split at ok
  · next h =>
      cases ok
      have d := separate h.1 ht diff
      obtain ⟨gen, len, size, left, right, slot, clear⟩ := ht
      refine ⟨gen, len, size, keep_boundary left, keep_boundary right, slot, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with eq | mem
      · unfold disjoint at d
        omega
      · exact clear x mem
  · contradiction

theorem join_frame (ok : join b s t = some (b',r)) (hl : owns b l) (ds : s ≠ l) (dt : t ≠ l) :
    owns b' l := by
  unfold join at ok
  split at ok
  · next h =>
      cases ok
      have a := separate h.1 hl ds
      have c := separate h.2.1 hl dt
      have := h.1.2.1
      have := h.2.1.2.1
      obtain ⟨gen, len, size, left, right, slot, clear⟩ := hl
      unfold disjoint at a c
      refine ⟨gen, len, size, keep_other_boundary left (by omega),
              keep_other_boundary right (by omega), slot, ?_⟩
      intro x hx
      exact clear x (List.mem_filter.mp hx).1
  · contradiction

/-- Only an active handle covering the entire allocation may free it. -/
def free (b : Block α) (s : Handle) : Option (Block α) :=
  if owns b s ∧ s.lo = 0 ∧ s.hi = b.cells.size then
    some ⟨b.slot, b.generation, #[], []⟩
  else none

theorem freed (ok : free b s = some b') :
    owns b s ∧ s.lo = 0 ∧ s.hi = b.cells.size ∧
    b'.cells.size = 0 ∧ b'.generation = b.generation := by
  unfold free at ok
  split at ok
  · next h =>
      cases ok
      exact ⟨h.1, h.2.1, h.2.2, rfl, rfl⟩
  · contradiction

theorem no_alias_at_free (ok : free b s = some b') (ht : owns b t) : s = t := by
  obtain ⟨hs, lo, hi, _⟩ := freed ok
  apply Classical.byContradiction
  intro diff
  have d := separate hs ht diff
  obtain ⟨_, _, _, _⟩ := ht
  unfold disjoint at d
  omega

theorem vacant (ok : free b s = some b') (t : Handle) : ¬owns b' t := by
  have := (freed ok).2.2.2.1
  rintro ⟨_, _, _, _⟩
  omega

theorem no_double_free (ok : free b s = some b') (t : Handle) : free b' t = none := by
  simp [free, vacant ok t]

theorem no_use_after_free (ok : free b s = some b') (t : Handle) (i : Nat) (v : α) :
    read b' t i = none ∧ write b' t i v = none :=
  reject_access (fun h => vacant ok t h.1) v

theorem stale (old : s.generation < b.generation) (i : Nat) (v : α) :
    read b s i = none ∧ write b s i v = none ∧ free b s = none := by
  have dead : ¬owns b s := fun h => Nat.ne_of_lt old h.1
  have rejected := reject_access (b := b) (s := s) (i := i) (fun h => dead h.1) v
  exact ⟨rejected.1, rejected.2, by simp [free, dead]⟩

/-- Even reusing the same size and offset cannot restore an old handle. -/
theorem reused {fresh : Block α} (released : free b s = some b')
    (again : allocate b' n v = some (fresh,t)) (old : owns b l) (i : Nat) (x : α) :
    read fresh l i = none ∧ write fresh l i x = none ∧ free fresh l = none := by
  have := (freed released).2.2.2.2
  have := (allocated again).2.2.2.2.1
  have := old.1
  exact stale (by omega) i x

theorem wrong_slot (diff : s.slot ≠ b.slot) (i : Nat) (v : α) :
    read b s i = none ∧ write b s i v = none ∧ free b s = none := by
  have dead : ¬owns b s := fun h => diff h.2.2.2.2.2.1
  have rejected := reject_access (b := b) (s := s) (i := i) (fun h => dead h.1) v
  exact ⟨rejected.1, rejected.2, by simp [free, dead]⟩

/-- Index addition fits in unsigned 64-bit arithmetic when capacity fits. -/
theorem index64 (h : access b s i) (fits : b.cells.size < 2^64) :
    (UInt64.ofNat s.lo + UInt64.ofNat i).toNat = s.lo+i ∧ s.lo+i < b.cells.size := by
  have bound := bounded h
  refine ⟨?_, bound⟩
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show s.lo < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- A history threads the current block through successful updates.
Reads and rejected operations leave it unchanged. -/
inductive History : Block α → Block α → Prop
  | idle (b) : History b b
  | alloc {b c n v s} : allocate b n v = some (c,s) → History b c
  | split {b c s n l r} : splitAt b s n = some (c,l,r) → History b c
  | merge {b c s t r} : join b s t = some (c,r) → History b c
  | put {b c s i v} : write b s i v = some c → History b c
  | release {b c s} : free b s = some c → History b c
  | trans {b c d} : History b c → History c d → History b d

/-- Once retired, a generation stays retired through any later history. -/
theorem retired (path : History b b') {g : Nat}
    (old : g < b.generation ∨ (g = b.generation ∧ b.cells.size = 0)) :
    g < b'.generation ∨ (g = b'.generation ∧ b'.cells.size = 0) := by
  induction path with
  | idle => exact old
  | alloc ok =>
    have := (allocated ok).2.2.2.2.1
    omega
  | split ok =>
    unfold splitAt at ok
    dsimp only at ok
    split at ok
    · cases ok; exact old
    · contradiction
  | merge ok =>
    unfold join at ok
    split at ok
    · cases ok; exact old
    · contradiction
  | put ok =>
    unfold write at ok
    split at ok
    · cases ok; simpa only [updated, Array.size_set] using old
    · contradiction
  | release ok =>
    have := (freed ok).2.2.2
    omega
  | trans _ _ first second => exact second (first old)

/-- Handles issued before release stay invalid across any number of reuses. -/
theorem never_revives {later : Block α} (released : free b s = some b')
    (path : History b' later) (old : t.generation ≤ b.generation) (i : Nat) (v : α) :
    read later t i = none ∧ write later t i v = none ∧ free later t = none := by
  have := (freed released).2.2.2
  rcases retired path (g := t.generation) (by omega) with earlier | vacant
  · exact stale earlier i v
  · have dead : ¬owns later t := by
      rintro ⟨_, _, _, _⟩
      omega
    have rejected := reject_access (b := later) (s := t) (i := i) (fun h => dead h.1) v
    exact ⟨rejected.1, rejected.2, by simp [free, dead]⟩

theorem unchanged_read (cells : b'.cells = b.cells) (child : access b' t i)
    (parent : access b s j) (same : t.lo+i = s.lo+j) : read b' t i = read b s j := by
  rw [read, dif_pos child, read, dif_pos parent]
  exact congrArg some (getElem_congr cells same (bounded child))

/-- Slicing changes the index origin without copying any data. -/
theorem split_reads (ok : splitAt b s n = some (b',l,r)) :
    (∀ i, i < n → read b' l i = read b s i) ∧
    (∀ i, n + i < s.hi - s.lo → read b' r i = read b s (n+i)) := by
  obtain ⟨hl,hr,_⟩ := split_valid ok
  unfold splitAt at ok
  dsimp only at ok
  split at ok
  · next h =>
      cases ok
      constructor
      · intro i hi
        exact unchanged_read rfl ⟨hl, by change s.lo+i < s.lo+n; omega⟩ ⟨h.1, by omega⟩ rfl
      · intro i hi
        exact unchanged_read rfl ⟨hr, by change s.lo+n+i < s.hi; omega⟩ ⟨h.1, by omega⟩
          (Nat.add_assoc _ _ _)
  · contradiction

theorem write_access (ok : write b s i v = some b') (t : Handle) (j : Nat) :
    access b' t j ↔ access b t j := by
  unfold write at ok
  split at ok
  · next h =>
      cases ok
      exact access_updated h v
  · contradiction

theorem allocate_free (ok : allocate b n v = some (b',s)) :
    free b' s = some ⟨b.slot, b.generation+1, #[], []⟩ := by
  obtain ⟨owner, lo, hi, size, _⟩ := allocated ok
  rw [free, if_pos ⟨owner, lo, hi.trans size.symm⟩]
  unfold allocate at ok
  split at ok
  · cases ok; rfl
  · contradiction

end CLean.Region
