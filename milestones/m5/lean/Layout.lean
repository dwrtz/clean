
namespace RingProof

def limit : Nat := 2^61
def Pow (cap : Nat) : Prop := ∃ q : Nat, cap = 2^q

theorem pow_pos {cap : Nat} (h : Pow cap) : 0 < cap := by
  obtain ⟨q, rfl⟩ := h
  exact Nat.two_pow_pos q

-- Zero capacity represents an unallocated empty buffer. All theorems about
-- actual accesses require positive capacity, so they never take a C remainder by zero.
def idx (mask : Bool) (position cap : Nat) : Nat :=
  if mask then position &&& (cap-1) else position % cap

theorem idx_eq (mask : Bool) (position cap : Nat) (h : Pow cap) :
    idx mask position cap = position % cap := by
  obtain ⟨q, rfl⟩ := h
  cases mask
  · rfl
  · exact Nat.and_two_pow_sub_one_eq_mod position q

theorem idx_lt (mask : Bool) (position cap : Nat) (h : Pow cap) :
    idx mask position cap < cap := by
  rw [idx_eq mask position cap h]
  exact Nat.mod_lt position (pow_pos h)

theorem idx_wrap (mask : Bool) (position cap : Nat) (h : Pow cap) :
    idx mask (position+cap) cap = idx mask position cap := by
  simp only [idx_eq _ _ cap h, Nat.add_mod_right]

-- Reading i past an advanced head addresses the same physical word as a
-- single advance from the old head. This includes exact wrap at the end.
theorem idx_advance (mask : Bool) (position i cap : Nat) (h : Pow cap) :
    idx mask (idx mask position cap + i) cap = idx mask (position + i) cap := by
  simp only [idx_eq _ _ cap h, Nat.mod_add_mod]

theorem idx_offset (mask : Bool) (head i cap : Nat) (h : Pow cap)
    (hh : head < cap) (hi : i ≤ cap) :
    idx mask (head+i) cap = if head+i < cap then head+i else head+i-cap := by
  rw [idx_eq mask _ cap h]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem idx_inj (mask : Bool) (head i j cap : Nat) (h : Pow cap)
    (hh : head < cap) (hi : i < cap) (hj : j < cap) :
    idx mask (head+i) cap = idx mask (head+j) cap ↔ i = j := by
  rw [idx_offset mask head i cap h hh (Nat.le_of_lt hi), idx_offset mask head j cap h hh (Nat.le_of_lt hj)]
  split <;> split <;> omega

-- The caller has already wrapped start. The first copy stops at the
-- allocation boundary, and any second copy starts at physical offset zero.
def first (start n cap : Nat) : Nat := min n (cap-start)
def second (start n cap : Nat) : Nat := n - first start n cap

def splitAddr (start n j cap : Nat) : Nat :=
  if j < first start n cap then start+j else j - first start n cap

theorem split_bounds (start n cap : Nat) (hs : start < cap) (hn : n ≤ cap) :
    first start n cap + second start n cap = n ∧
    start + first start n cap ≤ cap ∧ second start n cap ≤ start ∧
    (0 < n → 0 < first start n cap) := by
  unfold second first
  omega

theorem split_eq (mask : Bool) (start n j cap : Nat) (h : Pow cap)
    (hs : start < cap) (hn : n ≤ cap) (hj : j < n) :
    splitAddr start n j cap = idx mask (start+j) cap := by
  rw [idx_offset mask start j cap h hs (by omega)]
  unfold splitAddr first
  split <;> split <;> omega

-- In writes offset is the existing length, in reads it is a logical
-- offset into initialized words, and in a reallocation it is zero.
def addr (mask split : Bool) (head offset n j cap : Nat) : Nat :=
  if split then splitAddr (idx mask (head+offset) cap) n j cap
  else idx mask (head+offset+j) cap

theorem addr_eq (mask split : Bool) (head offset n j cap : Nat) (h : Pow cap)
    (hn : n ≤ cap) (hj : j < n) :
    addr mask split head offset n j cap = (head+offset+j) % cap := by
  unfold addr
  split
  · rw [split_eq mask _ n j cap h (idx_lt mask _ cap h) hn hj,
      idx_advance mask _ j cap h, idx_eq mask _ cap h]
  · exact idx_eq mask _ cap h

theorem addr_lt (mask split : Bool) (head offset n j cap : Nat) (h : Pow cap)
    (hn : n ≤ cap) (hj : j < n) :
    addr mask split head offset n j cap < cap := by
  rw [addr_eq mask split head offset n j cap h hn hj]
  exact Nat.mod_lt _ (pow_pos h)

theorem addr_safe (mask split : Bool) (head offset n j cap : Nat) (h : Pow cap)
    (hn : n ≤ cap) (hj : j < n) (hh : head < cap)
    (ho : offset+n ≤ cap) (hc : cap ≤ limit) :
    head+offset+j < 2*cap ∧ head+offset+j ≤ 18446744073709551615 ∧
    addr mask split head offset n j cap < cap := by
  change cap ≤ 2305843009213693952 at hc
  exact ⟨by omega, by omega, addr_lt mask split head offset n j cap h hn hj⟩

theorem tail_advance (mask : Bool) (head len i cap : Nat) (h : Pow cap) :
    idx mask (idx mask (head+len) cap + i) cap = (head+len+i) % cap := by
  rw [idx_advance mask _ i cap h, idx_eq mask _ cap h]

-- Reading an initialized word after a dequeue gives the old word at n+i.
theorem read_advance (mask : Bool) (head n i cap : Nat) (h : Pow cap) :
    idx mask (idx mask (head+n) cap + i) cap = idx mask (head+(n+i)) cap := by
  rw [idx_advance mask _ i cap h, Nat.add_assoc]

-- In particular, earlier stores by append cannot clobber later source reads.
theorem append_disjoint (mask : Bool) (head len offset n i j cap : Nat) (h : Pow cap)
    (hh : head < cap) (range : offset+n ≤ len) (room : len+n ≤ cap) (hi : i < n) (hj : j < n) :
    idx mask (head+offset+i) cap ≠ idx mask (head+len+j) cap := by
  rw [Nat.add_assoc head offset i, Nat.add_assoc head len j]
  intro eq
  have same := (idx_inj mask head (offset+i) (len+j) cap h hh (by omega) (by omega)).mp eq
  omega

theorem advance_safe (head n cap : Nat) (hh : head < cap) (hn : n ≤ cap) (hc : cap ≤ limit) :
    head+n < 2*cap ∧ head+n ≤ 18446744073709551615 := by
  change cap ≤ 2305843009213693952 at hc
  omega

theorem split_safe (start n cap : Nat) (hs : start < cap) (hn : n ≤ cap) (hc : cap ≤ limit) :
    start + first start n cap ≤ cap ∧ second start n cap ≤ start ∧
    first start n cap * 4 ≤ 18446744073709551615 ∧
    second start n cap * 4 ≤ 18446744073709551615 ∧
    (0 < n → 0 < first start n cap) ∧
    (first start n cap < n → 0 < second start n cap) := by
  change cap ≤ 2305843009213693952 at hc
  unfold second first
  omega

-- Apply this to a physical memory reader for reserve/read, or to the
-- identity function for the sequence of destination addresses of write.
def twoRuns {α : Type} (atSlot : Nat → α) (start n cap : Nat) : List α :=
  ((List.range (first start n cap)).map fun i => atSlot (start+i)) ++
  ((List.range (second start n cap)).map atSlot)

def loopOrder {α : Type} (atSlot : Nat → α) (mask : Bool) (start n cap : Nat) : List α :=
  (List.range n).map fun i => atSlot (idx mask (start+i) cap)

theorem twoRuns_eq {α : Type} (atSlot : Nat → α) (mask : Bool) (start n cap : Nat)
    (h : Pow cap) (hs : start < cap) (hn : n ≤ cap) :
    twoRuns atSlot start n cap = loopOrder atSlot mask start n cap := by
  have total := (split_bounds start n cap hs hn).1
  unfold twoRuns loopOrder
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_range, total]
  · intro j _ hj
    simp only [List.length_map, List.length_range] at hj
    have same := split_eq mask start n j cap h hs hn hj
    rw [List.getElem_map, List.getElem_range, ← same]
    by_cases front : j < first start n cap
    · rw [List.getElem_append_left (by simpa using front), List.getElem_map, List.getElem_range,
          splitAddr, if_pos front]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt front), List.getElem_map,
          List.getElem_range, List.length_map, List.length_range, splitAddr, if_neg front]

-- A zero-word request needs no buffer. This is the only case admitted
-- here for zero capacity. Both lists are definitionally empty in that case.
theorem copy_order (atSlot : Nat → Vec.Word) (mask : Bool) (start n cap : Nat)
    (h : n = 0 ∨ (Pow cap ∧ start < cap)) (hn : n ≤ cap) :
    twoRuns atSlot start n cap = loopOrder atSlot mask start n cap := by
  rcases h with rfl | ⟨hp, hs⟩
  · simp [twoRuns, first, second, loopOrder]
  · exact twoRuns_eq atSlot mask start n cap hp hs hn

end RingProof
