import Std

namespace Vec

abbrev Word := Fin 4294967296
def maxCap : Nat := 4611686018427387903

/- Both loops extend a contiguous initialized prefix. Each body reads a value,
   checks that the destination index is the next free slot in the block, writes
   one word, then advances a size_t index. The list models logical contents
   rather than the uninitialized remainder of the backing allocation.

   A missing source word, a gap, an out-of-bounds write, a wrapping increment
   or exhaustion of the iteration budget yields none. At exit we expose just
   the requested prefix. Shrinking never reads the discarded suffix. -/
def writeLoop (read : Nat → Option Word) (step target cap : Nat) :
    Nat → Nat → List Word → Option (List Word)
  | 0, _, _ => none
  | fuel+1, i, written =>
    if i < target then
      if i = written.length ∧ i < cap ∧ i + step ≤ 18446744073709551615 then
        match read i with
        | none => none
        | some w => writeLoop read step target cap fuel (i+step) (written ++ [w])
      else none
    else if target ≤ written.length then some (written.take target) else none

def copy (step : Nat) (xs : List Word) (cap : Nat) : Option (List Word) :=
  writeLoop (fun j => xs[j]?) step xs.length cap (xs.length+1) 0 []

def fill (step : Nat) (xs : List Word) (k : Nat) (val : Word) (cap : Nat) :
    Option (List Word) :=
  if xs.length ≤ cap then
    writeLoop (fun _ => some val) step k cap (k-xs.length+1) xs.length xs
  else none

def resized (xs : List Word) (k : Nat) (val : Word) : List Word :=
  xs.take k ++ List.replicate (k-xs.length) val

theorem resized_length (xs : List Word) (k : Nat) (val : Word) :
    (resized xs k val).length = k := by
  simp only [resized, List.length_append, List.length_take, List.length_replicate]
  omega

-- Propose a relation I(index, target, capacity). It must hold on entry
-- for both copy and fill, preserve itself, and justify every destination
-- access and the index increment on a taken edge. The proof generator
-- supplies this witness without changing the statement of API.
def SafeInvariant (I : Nat → Nat → Nat → Prop) : Prop :=
  (∀ i k cap, i ≤ k → k ≤ cap → cap ≤ maxCap → I i k cap) ∧
  (∀ i k cap, I i k cap → i < k →
    i < cap ∧ i + 1 ≤ 18446744073709551615 ∧ I (i+1) k cap)

def HasCopyInvariant : Prop := ∃ I, SafeInvariant I

-- The data invariant is written = ys.take i. The reader need only be defined for
-- the part still to be written, so the same argument handles both loop bodies.
theorem writeLoop_ok (inv : HasCopyInvariant) (read : Nat → Option Word) (ys : List Word) (k cap : Nat)
    (hk : ys.length = k) (hc : k ≤ cap) (hb : cap ≤ maxCap)
    (fuel i : Nat) (hi : i ≤ k) (hf : k-i < fuel)
    (hr : ∀ j, i ≤ j → j < k → read j = ys[j]?) :
    writeLoop read 1 k cap fuel i (ys.take i) = some ys := by
  obtain ⟨I, entry, edge⟩ := inv
  have bound : I i k cap := entry i k cap hi hc hb
  clear entry hc hb
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [writeLoop]
    by_cases h : i < k
    · have inRange : i < ys.length := by omega
      obtain ⟨inside, representable, next⟩ := edge i k cap bound h
      have room : i = (ys.take i).length ∧ i < cap ∧ i+1 ≤ 18446744073709551615 := by
        refine ⟨?_, inside, representable⟩
        rw [List.length_take]
        omega
      rw [if_pos h, if_pos room, hr i (by omega) h, List.getElem?_eq_getElem inRange]
      simp only [List.take_append_getElem inRange]
      exact ih (i+1) (by omega) (by omega) (fun j hj hj' => hr j (by omega) hj') next
    · have eq : i = k := by omega
      rw [if_neg h, eq, List.take_of_length_le (show ys.length ≤ k by omega)]
      rw [if_pos (show k ≤ ys.length by omega), List.take_of_length_le (show ys.length ≤ k by omega)]

theorem copy_ok (inv : HasCopyInvariant) (xs : List Word) (cap : Nat) (a : xs.length ≤ cap) (b : cap ≤ maxCap) :
    copy 1 xs cap = some xs := by
  simpa [copy] using writeLoop_ok inv (fun j => xs[j]?) xs xs.length cap rfl a b
    (xs.length+1) 0 (by omega) (by omega) (fun _ _ _ => rfl)

theorem fill_ok (inv : HasCopyInvariant) (xs : List Word) (k : Nat) (val : Word) (cap : Nat)
    (a : xs.length ≤ cap) (b : k ≤ cap) (c : cap ≤ maxCap) :
    fill 1 xs k val cap = some (resized xs k val) := by
  rw [fill, if_pos a]
  by_cases hk : xs.length ≤ k
  · have hr : ∀ j, xs.length ≤ j → j < k → some val = (resized xs k val)[j]? := by
      intro j hj hj'
      rw [resized, List.take_of_length_le hk, List.getElem?_append_right hj,
        List.getElem?_replicate, if_pos (show j-xs.length < k-xs.length by omega)]
    have prefixEq : (resized xs k val).take xs.length = xs := by
      rw [resized, List.take_of_length_le hk]
      simp
    have ok := writeLoop_ok inv (fun _ => some val) (resized xs k val) k cap
      (resized_length xs k val) b c (k-xs.length+1) xs.length hk (by omega) hr
    rw [prefixEq] at ok
    exact ok
  · have hle : k ≤ xs.length := by omega
    have d : k - xs.length = 0 := by omega
    simp [writeLoop, resized, d, hle]

end Vec


namespace Vec

-- IDs are allocation generations. Reuse of a physical address does not reuse an ID.
-- The pool describes the vector's private portion of the heap. Other owners are framed out.
structure Pool where
  issued : Nat
  released : Nat
  live : List Nat

structure State where
  ptr : Option Nat
  len : Nat
  cap : Nat
  xs : List Word
  pool : Pool

structure Valid (s : State) : Prop where
  initialized : s.xs.length = s.len
  space : s.len ≤ s.cap
  bytes : s.cap ≤ maxCap
  shape : s.ptr = none ↔ s.cap = 0
  ownership : s.pool.live = s.ptr.toList
  age : ∀ p, s.ptr = some p → p < s.pool.issued
  ledger : s.pool.released + s.pool.live.length = s.pool.issued

-- This is the small command language after typed recognition of the C statements.
structure Program where
  initLen : Nat
  initCap : Nat
  destroyFrees : Nat
  reserveFrees : Nat
  copyStep : Nat
  fillStep : Nat
  oomSuccess : Bool
  initial : Nat
  factor : Nat
  popEmpty : Bool
  -- Copy length ≥ cutoff selects guarded memcpy. Zero always selects it.
  -- SIZE_MAX always selects the element loop because len ≤ maxCap.
  cutoff : Nat
  early : Bool
  tail : Bool
  refuse : Bool

def policy (mode : Nat) : Program := ⟨0, 0, 1, 1, 1, 1, false, 4, 2, false, mode, false, false, false⟩

-- A conditional release does nothing on NULL. A second free of a consumed ID fails.
def retire (ptr : Option Nat) : Nat → Pool → Option Pool
  | 0, h => some h
  | k+1, h =>
    match ptr with
    | none => retire ptr k h
    | some p =>
      if p ∈ h.live then
        retire ptr k {h with live := h.live.erase p, released := h.released + 1}
      else none

def allocate (h : Pool) : Pool :=
  {h with issued := h.issued+1, live := h.issued :: h.live}

def vacated (issued : Nat) : Pool := ⟨issued, issued, []⟩
def singleton (issued : Nat) : Pool := ⟨issued+1, issued, [issued]⟩

theorem release_current (s : State) (h : Valid s) :
    retire s.ptr 1 s.pool = some (vacated s.pool.issued) := by
  have own := h.ownership
  have count := h.ledger
  cases hp : s.ptr with
  | none =>
    simp [hp] at own
    simp [own] at count
    simp [retire, vacated, ← count]
    cases s with
    | mk ptr len cap xs pool =>
      cases pool
      simp_all
  | some p =>
    simp [hp] at own
    simp [own] at count
    simp [retire, own, vacated, count]

theorem release_after_copy (s : State) (h : Valid s) :
    retire s.ptr 1 (allocate s.pool) = some (singleton s.pool.issued) := by
  have own := h.ownership
  have count := h.ledger
  cases hp : s.ptr with
  | none =>
    simp [hp] at own
    simp [own] at count
    simp [retire, allocate, own, count, singleton]
  | some p =>
    have ne : s.pool.issued ≠ p := Nat.ne_of_gt (h.age p hp)
    simp [hp] at own
    simp [own] at count
    simp [retire, allocate, own, singleton, count, ne, Ne.symm ne]

def empty (epoch : Nat) : State := ⟨none, 0, 0, [], vacated epoch⟩

def init (p : Program) (pool : Pool) : State :=
  ⟨none, p.initLen, p.initCap, [], pool⟩

def destroy (p : Program) (s : State) : Option State :=
  (retire s.ptr p.destroyFrees s.pool).map (init p)

theorem valid_empty (e : Nat) : Valid (empty e) := by
  constructor <;> simp [empty, vacated]

theorem init_correct (mode : Nat) (e : Nat) : init (policy mode) (vacated e) = empty e ∧ Valid (empty e) :=
  ⟨rfl, valid_empty e⟩

theorem destroy_correct (mode : Nat) (s : State) (h : Valid s) :
    destroy (policy mode) s = some (empty s.pool.issued) := by
  change (retire s.ptr 1 s.pool).map (init (policy mode)) = _
  rw [release_current s h]
  rfl

-- Every positive-length buffer is reachable through its live owning pointer.
def reachable (s : State) : Prop := ∃ id, s.ptr = some id ∧ id ∈ s.pool.live
instance (s : State) : Decidable (reachable s) :=
  match e : s.ptr with
  | none => isFalse (by simp [reachable, e])
  | some id =>
    if test : id ∈ s.pool.live then isTrue ⟨id,e,test⟩
    else isFalse (by simp [reachable, e, test])

theorem hasOwner (s : State) (h : Valid s) (k : 0 < s.cap) : reachable s := by
  have ne : s.ptr ≠ none := fun eq => (Nat.ne_of_gt k) (h.shape.mp eq)
  cases hp : s.ptr with
  | none => exact False.elim (ne hp)
  | some id => exact ⟨id, hp, by simp [h.ownership, hp]⟩

end Vec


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


namespace RingProof

abbrev Word := Vec.Word
structure Code where
  mask : Bool
  split : Bool
  cutoff : Nat
  release : Bool

structure Ring extends Vec.State where
  head : Nat

structure Well (s : Ring) : Prop where
  own : Vec.Valid s.toState
  fits : s.cap ≤ limit
  form : (s.cap = 0 ∧ s.head = 0) ∨ (Pow s.cap ∧ s.head < s.cap ∧ 4 ≤ s.cap)

def blank (epoch : Nat) : Ring := ⟨Vec.empty epoch,0⟩

theorem blank_ok (e : Nat) : Well (blank e) :=
  ⟨Vec.valid_empty e, Nat.zero_le _, Or.inl ⟨rfl,rfl⟩⟩

theorem nonzero {s : Ring} (w : Well s) (p : 0 < s.cap) :
    Pow s.cap ∧ s.head < s.cap ∧ 4 ≤ s.cap := w.form.resolve_left (fun h => by omega)

-- The fuel is a proof bound, not a C runtime counter.
def grow (need : Nat) : Nat → Nat → Nat
  | 0,c => c
  | fuel+1,c => if c < need then grow need fuel (c*2) else c

def nextCap (c k : Nat) := grow k 61 (if c = 0 then 4 else c)

theorem grow_ok (need fuel c e : Nat) (size : need ≤ limit) (shape : c = 2^e)
    (low : 4 ≤ c) (high : c ≤ limit) (enough : 61 ≤ e + fuel)
    (prev : c = 4 ∨ c/2 < need) :
    let k := grow need fuel c
    need ≤ k ∧ k ≤ limit ∧ Pow k ∧ 4 ≤ k ∧ (k = 4 ∨ k/2 < need) := by
  induction fuel generalizing c e with
  | zero =>
    have le : limit ≤ c := by
      rw [shape]
      exact Nat.pow_le_pow_right (by decide) (by omega : 61 ≤ e)
    exact ⟨by unfold grow; omega,high,⟨e,shape⟩,low,prev⟩
  | succ fuel ih =>
    rw [grow]
    split
    next small =>
      have p : 2^e < (2:Nat)^61 := by rw [← shape]; exact Nat.lt_of_lt_of_le small size
      have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:Nat))).mp p
      have sn : c*2 = 2^(e+1) := by rw [Nat.pow_succ,shape]
      have good : c*2 ≤ limit := by
        rw [sn]
        exact Nat.pow_le_pow_right (by decide) (by omega : e+1 ≤ 61)
      exact ih (c*2) (e+1) sn (by omega) good (by omega) (Or.inr (by omega))
    next ok => exact ⟨by omega,high,⟨e,shape⟩,low,prev⟩

theorem rounded (s : Ring) (w : Well s) (need : Nat) (larger : s.cap < need)
    (fits : need ≤ limit) :
    let k := nextCap s.cap need
    need ≤ k ∧ k ≤ limit ∧ Pow k ∧ 4 ≤ k ∧ (k = 4 ∨ k/2 < need) := by
  unfold nextCap
  split
  · exact grow_ok need 61 4 2 fits rfl (by decide) (by decide) (by decide) (Or.inl rfl)
  · obtain ⟨⟨e,hp⟩,_,lo⟩ := nonzero w (by omega)
    exact grow_ok need 61 s.cap e fits hp lo w.fits (by omega) (Or.inr (by omega))

-- An address in the circular allocation maps back to a logical word. A slot
-- outside the live prefix is intentionally undefined.
def logical (head cap a : Nat) := if head ≤ a then a-head else cap-head+a

def cell (s : Ring) (a : Nat) : Option Word :=
  if a < s.cap then s.xs[logical s.head s.cap a]? else none

theorem cell_eq (s : Ring) (w : Well s) (i : Nat) (hi : i < s.cap) :
    cell s ((s.head+i) % s.cap) = s.xs[i]? := by
  obtain ⟨pw,hh,_⟩ := nonzero w (by omega)
  rw [cell, if_pos (Nat.mod_lt _ (by omega : 0 < s.cap))]
  have back : logical s.head s.cap ((s.head+i)%s.cap) = i := by
    rw [← idx_eq false _ _ pw, idx_offset false _ _ _ pw hh (by omega)]
    unfold logical
    split <;> split <;> omega
  rw [back]

def bulk (p : Code) (n : Nat) := p.split && decide (p.cutoff ≤ n)

-- The two-segment intrinsic is represented by reading its two contiguous
-- address intervals in order. The scalar path reads one circular slot at a time.
def gather (p : Code) (s : Ring) (off n : Nat) (two : Bool) :=
  Vec.writeLoop (fun j => cell s (addr p.mask two s.head off n j s.cap))
    1 n n (n+1) 0 []

theorem gather_ok (inv : Vec.HasCopyInvariant) (p : Code) (s : Ring) (w : Well s)
    (off n : Nat) (two : Bool) (live : off+n ≤ s.len) :
    gather p s off n two = some ((s.xs.drop off).take n) := by
  have hlen := w.own.initialized
  have room := w.own.space
  have cap := w.own.bytes
  have desired : ((s.xs.drop off).take n).length = n := by
    rw [List.length_take,List.length_drop]
    omega
  have body : ∀ j, 0 ≤ j → j < n →
      cell s (addr p.mask two s.head off n j s.cap) = ((s.xs.drop off).take n)[j]? := by
    intro j _ hj
    have pw := (nonzero w (by omega)).1
    rw [addr_eq _ _ _ _ _ _ _ pw (by omega) hj,Nat.add_assoc,
        cell_eq s w (off+j) (by omega),List.getElem?_take,if_pos hj,List.getElem?_drop]
  simpa [gather] using Vec.writeLoop_ok inv
    (fun j => cell s (addr p.mask two s.head off n j s.cap)) _ n n desired
    (by omega) (by omega) (n+1) 0 (by omega) (by omega) body

end RingProof


namespace RingProof

structure Reply where
  after : Ring
  ok : Bool
  out : List Word

def no (s : Ring) : Reply := ⟨s,false,[]⟩
def yes (s : Ring) : Reply := ⟨s,true,[]⟩
def Sound (s : Ring) (r : Reply) := Well r.after ∧ (r.ok = false → r = no s)

def moved (s : Ring) (k : Nat) : Ring :=
  ⟨⟨some s.pool.issued,s.len,k,s.xs,Vec.singleton s.pool.issued⟩,0⟩

def store (s : Ring) (xs : List Word) : Ring :=
  {s with len := s.len + xs.length, xs := s.xs ++ xs}

def rest (s : Ring) (n head : Nat) : Ring :=
  {s with len := s.len-n, head := head, xs := s.xs.drop n}

theorem moved_ok (s : Ring) (w : Well s) (need : Nat)
    (larger : s.cap < need) (fits : need ≤ limit) :
    Well (moved s (nextCap s.cap need)) ∧ need ≤ nextCap s.cap need := by
  obtain ⟨room,bytes,power,minimum,_⟩ := rounded s w need larger fits
  have old := w.own.space
  have max : nextCap s.cap need ≤ Vec.maxCap :=
    Nat.le_trans bytes (by decide : limit ≤ Vec.maxCap)
  refine ⟨⟨?_,bytes,Or.inr ⟨power,by simp [moved]; omega,minimum⟩⟩,room⟩
  constructor <;> simp [moved, Vec.singleton, w.own.initialized] <;> omega

theorem store_ok (s : Ring) (w : Well s) (xs : List Word)
    (room : s.len+xs.length ≤ s.cap) : Well (store s xs) := by
  have h := w.own
  exact ⟨⟨by simp [store,h.initialized],room,h.bytes,h.shape,h.ownership,h.age,h.ledger⟩,w.fits,w.form⟩

-- A write leaves every old slot unchanged and stores each new word at
-- precisely the physical address used by its scalar or two-span path.
theorem store_words (s : Ring) (w : Well s) (xs : List Word)
    (room : s.len+xs.length ≤ s.cap) (p : Code) (two : Bool) :
    (∀ j, j < s.len →
      cell (store s xs) ((s.head+j)%s.cap) = cell s ((s.head+j)%s.cap)) ∧
    (∀ j, j < xs.length →
      let a := addr p.mask two s.head s.len xs.length j s.cap
      a < s.cap ∧ cell (store s xs) a = xs[j]?) := by
  have ok := store_ok s w xs room
  have length := w.own.initialized
  constructor
  · intro j hj
    have lim : j < s.cap := by omega
    rw [cell_eq s w j lim]
    exact (cell_eq (store s xs) ok j lim).trans
      (List.getElem?_append_left (show j < s.xs.length by omega))
  · intro j hj
    obtain ⟨power,_,_⟩ := nonzero w (by omega)
    dsimp only
    refine ⟨addr_lt _ _ _ _ _ _ _ power (by omega) hj, ?_⟩
    rw [addr_eq _ _ _ _ _ _ _ power (by omega) hj,Nat.add_assoc]
    refine (cell_eq (store s xs) ok (s.len+j) (by change s.len+j < s.cap; omega)).trans ?_
    change (s.xs ++ xs)[s.len+j]? = _
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left]

theorem rest_ok (s : Ring) (w : Well s) (n head : Nat) (hh : head < s.cap) :
    Well (rest s n head) := by
  obtain ⟨hp,_,minimum⟩ := nonzero w (by omega)
  have h := w.own
  have room := h.space
  exact ⟨⟨by simp [rest,h.initialized],by change s.len-n ≤ s.cap; omega,h.bytes,
           h.shape,h.ownership,h.age,h.ledger⟩,w.fits,Or.inr ⟨hp,hh,minimum⟩⟩

-- Contract uses logical lists. No statement in it depends on a copy strategy.
def reserveSpec (s : Ring) (need : Nat) (grant : Bool) : Reply :=
  if need ≤ s.cap then yes s
  else if need ≤ limit ∧ grant then yes (moved s (nextCap s.cap need)) else no s

-- A rejected allocation is an ordinary false result. An attempted invalid
-- read or double retirement is an execution fault (none).
def reserve (p : Code) (s : Ring) (need : Nat) (grant : Bool) : Option Reply :=
  if need ≤ s.cap then some (yes s)
  else if need > limit then some (no s)
  else if grant then
    let k := nextCap s.cap need
    let h := Vec.allocate s.pool
    match gather p s 0 s.len (bulk p s.len) with
    | none => none
    | some copied =>
      match Vec.retire s.ptr (if p.release then 1 else 0) h with
      | none => none
      | some pool => some (yes ⟨⟨some s.pool.issued,s.len,k,copied,pool⟩,0⟩)
  else some (no s)

theorem reserve_ok (inv : Vec.HasCopyInvariant) (p : Code) (releases : p.release = true)
    (s : Ring) (w : Well s) (need : Nat) (grant : Bool) :
    reserve p s need grant = some (reserveSpec s need grant) := by
  rw [reserve,reserveSpec]
  by_cases old : need ≤ s.cap
  · rw [if_pos old,if_pos old]
  rw [if_neg old,if_neg old]
  by_cases big : need > limit
  · rw [if_pos big, if_neg (by omega)]
  rw [if_neg big]
  have good : need ≤ limit := by omega
  cases grant with
  | false => simp
  | true =>
    have read := gather_ok inv p s w 0 s.len (bulk p s.len) (by omega)
    rw [List.drop_zero,List.take_of_length_le (by exact Nat.le_of_eq w.own.initialized)] at read
    simp only [good, releases, and_self, ↓reduceIte, read, Vec.release_after_copy _ w.own]
    rfl

theorem reserve_post (s : Ring) (w : Well s) (k : Nat) (g : Bool) :
    let r := reserveSpec s k g
    Sound s r ∧ r.after.xs = s.xs ∧ r.after.len = s.len ∧ (r.ok = true → k ≤ r.after.cap) := by
  unfold reserveSpec
  split
  next small => exact ⟨⟨w, by simp [yes]⟩,rfl,rfl,fun _ => small⟩
  next grow =>
    split
    next cond =>
      obtain ⟨valid,room⟩ := moved_ok s w k (by omega) cond.1
      exact ⟨⟨valid,by simp [yes]⟩,rfl,rfl,fun _ => room⟩
    · exact ⟨⟨w,fun _ => rfl⟩,rfl,rfl,by simp [no]⟩

end RingProof


namespace RingProof

inductive Op where
  | reserve (k : Nat) (grant : Bool)
  | write (xs : List Word) (grant : Bool)
  | read (n : Nat)
  | append (off n : Nat) (grant : Bool)
  | destroy

-- For write and append the source is a logical snapshot. A successful
-- reservation preserves every live word even when it replaces the buffer.
def putSpec (s : Ring) (xs : List Word) (g : Bool) : Reply :=
  let r := reserveSpec s (s.len+xs.length) g
  if r.ok then yes (store r.after xs) else no s

def post (s : Ring) : Op → Reply
  | .reserve k g => reserveSpec s k g
  | .write xs g => putSpec s xs g
  | .append off n g =>
    if off+n ≤ s.len then putSpec s ((s.xs.drop off).take n) g else no s
  | .read n =>
    if n > s.len then no s
    else if n = 0 then yes s
    else ⟨rest s n ((s.head+n)%s.cap),true,s.xs.take n⟩
  | .destroy => yes (blank s.pool.issued)

-- Gather from the new owner after reserve. Stores use the physical
-- representation established by store_words. Internal scalar reads and
-- writes are disjoint by append_disjoint, permitting snapshot semantics.
def put (p : Code) (s : Ring) (n : Nat) (g : Bool)
    (load : Ring → Option (List Word)) : Option Reply :=
  if n > limit - s.len then some (no s)
  else match reserve p s (s.len+n) g with
    | none => none
    | some r =>
      if r.ok then (load r.after).map (fun xs => yes (store r.after xs))
      else some (no s)

def execute (p : Code) (s : Ring) : Op → Option Reply
  | .reserve k g => reserve p s k g
  | .write xs g =>
    if xs.length = 0 then some (yes s) else
      put p s xs.length g (fun t => Vec.copy 1 xs (t.cap - t.len))
  | .append off n g =>
    if off > s.len ∨ n > s.len - off then some (no s)
    else put p s n g (fun t => gather p t off n false)
  | .read n =>
    if n > s.len then some (no s)
    else if n = 0 then some (yes s)
    else (gather p s 0 n (bulk p n)).map (fun xs =>
      ⟨rest s n (idx p.mask (s.head+n) s.cap),true,xs⟩)
  | .destroy => (Vec.retire s.ptr 1 s.pool).map (fun pool => yes ⟨Vec.init (Vec.policy 0) pool,0⟩)

theorem no_ok {s : Ring} (w : Well s) : Sound s (no s) := ⟨w,fun _ => rfl⟩

theorem put_ok (inv : Vec.HasCopyInvariant) (p : Code) (free : p.release = true)
    (s : Ring) (w : Well s) (xs : List Word) (n : Nat) (g : Bool)
    (len : xs.length = n) (load : Ring → Option (List Word))
    (ready : ∀ t : Ring, Well t → t.len = s.len → t.xs = s.xs → s.len+n ≤ t.cap →
      load t = some xs) :
    put p s n g load = some (putSpec s xs g) ∧ Sound s (putSpec s xs g) := by
  have bound := w.fits
  have space := w.own.space
  simp only [put,putSpec,len]
  by_cases large : n > limit - s.len
  · rw [if_pos large]
    have fail : reserveSpec s (s.len+n) g = no s := by
      rw [reserveSpec, if_neg (by omega), if_neg (by omega)]
    rw [fail]
    exact ⟨rfl,no_ok w⟩
  rw [if_neg large,reserve_ok inv p free s w]
  have facts := reserve_post s w (s.len+n) g
  generalize reserveSpec s (s.len+n) g = r at *
  obtain ⟨⟨ok,_⟩,contents,length,room⟩ := facts
  cases flag : r.ok with
  | false => simp only [flag,Bool.false_eq_true,↓reduceIte]; exact ⟨trivial,no_ok w⟩
  | true =>
    have enough := room flag
    have get := ready r.after ok length contents enough
    simp only [flag,↓reduceIte,get,Option.map_some]
    exact ⟨trivial,store_ok _ ok _ (by omega),by simp [yes]⟩

structure API (p : Code) : Prop where
  step : ∀ s, Well s → ∀ op, execute p s op = some (post s op) ∧ Sound s (post s op)

theorem certify (p : Code) (free : p.release = true) (inv : Vec.HasCopyInvariant) : API p := by
  constructor
  intro s w op
  have space := w.own.space
  have shape := w.own.initialized
  cases op with
  | reserve k g => exact ⟨reserve_ok inv p free s w k g,(reserve_post s w k g).1⟩
  | destroy =>
    rw [execute,Vec.release_current _ w.own]
    exact ⟨rfl,blank_ok _,by simp [post,yes]⟩
  | write xs g =>
    rw [execute,post]
    split
    next zero =>
      have e : xs = [] := List.eq_nil_of_length_eq_zero zero
      have same : store s [] = s := by simp [store]
      simp [e,putSpec,reserveSpec,space,yes,same,Sound,w]
    next positive =>
      apply put_ok inv p free s w xs xs.length g rfl
      intro t wt length _ room
      have b := wt.own.bytes
      exact Vec.copy_ok inv xs _ (by omega) (by omega)
  | append off n g =>
    rw [execute,post]
    by_cases range : off+n ≤ s.len
    · rw [if_neg (by omega),if_pos range]
      have k : ((s.xs.drop off).take n).length = n := by
        rw [List.length_take,List.length_drop]
        omega
      apply put_ok inv p free s w _ n g k
      intro t wt length contents _
      rw [gather_ok inv p t wt off n false (by omega),contents]
    rw [if_pos (by omega),if_neg range]
    exact ⟨rfl,no_ok w⟩
  | read n =>
    rw [execute,post]
    by_cases big : n > s.len
    · rw [if_pos big,if_pos big]
      exact ⟨rfl,no_ok w⟩
    rw [if_neg big,if_neg big]
    by_cases zero : n = 0
    · rw [if_pos zero,if_pos zero]
      exact ⟨rfl,w,by simp [yes]⟩
    have h := (nonzero w (by omega)).1
    rw [if_neg zero,if_neg zero,gather_ok inv p s w 0 n _ (by omega),
        List.drop_zero,idx_eq _ _ _ h]
    exact ⟨rfl,rest_ok _ w n _ (Nat.mod_lt _ (by omega)),by simp⟩

theorem failure_preserves (p : Code) (api : API p) (s : Ring) (w : Well s)
    (op : Op) (r : Reply) (exec : execute p s op = some r) (fail : r.ok = false) :
    r.after = s ∧ r.out = [] := by
  rcases api.step s w op with ⟨step,_,same⟩
  have eq := Option.some.inj (exec.symm.trans step)
  have noChange := eq.trans (same (eq ▸ fail))
  rw [noChange]
  exact ⟨rfl,rfl⟩

def history (p : Code) : Ring → List Op → Option Ring
  | s, [] => some s
  | s, op :: ops => (execute p s op).bind (fun r => history p r.after ops)

def fifo : Ring → List Op → Ring
  | s, [] => s
  | s, op :: ops => fifo (post s op).after ops

theorem histories (p : Code) (api : API p) (s : Ring) (w : Well s) (ops : List Op) :
    history p s ops = some (fifo s ops) ∧ Well (fifo s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,w⟩
  | cons op ops ih =>
    obtain ⟨step,valid,_⟩ := api.step s w op
    rw [history,step,fifo]
    exact ih _ valid

def lifetime (p : Code) (ops : List Op) :=
  (history p (blank 0) ops).bind (fun t => (execute p t .destroy).map Reply.after)

theorem no_leak (p : Code) (api : API p) (ops : List Op) :
    lifetime p ops = some (blank (fifo (blank 0) ops).pool.issued) := by
  obtain ⟨run,valid⟩ := histories p api _ (blank_ok 0) ops
  simp only [lifetime,run,Option.bind_some, (api.step _ valid .destroy).1]
  rfl

-- A valid wrapped owner with two live elements and one allocation.
def wrapped : Ring := ⟨⟨some 0,2,4,[7,9],Vec.singleton 0⟩,3⟩
theorem wrapped_ok : Well wrapped := by
  refine ⟨?_,by change 4 ≤ limit; decide,Or.inr ⟨⟨2,rfl⟩,by decide,by decide⟩⟩
  constructor <;> simp [wrapped,Vec.maxCap,Vec.singleton]

theorem missing_free :
    let bad : Code := ⟨false,false,0,false⟩
    (execute bad wrapped (.reserve 5 true)).map (fun r => r.after.pool.live) = some [1,0] ∧
    ¬ API bad := by
  dsimp only
  refine ⟨by decide,fun api => ?_⟩
  have eq := (api.step wrapped wrapped_ok (.reserve 5 true)).1
  have err := congrArg (fun x => x.map (fun r => r.after.pool.live)) eq
  exact (by decide : some [1,0] ≠ some ([1] : List Nat)) err

end RingProof

namespace RingProof
open Vec

def incumbent : Code := ⟨false, false, 0, true⟩
def candidate : Code := ⟨true, true, 512, true⟩

theorem copy_invariant : HasCopyInvariant := by
  refine ⟨fun i k cap => i ≤ k ∧ k ≤ cap ∧ cap ≤ maxCap, ?_⟩
  unfold SafeInvariant maxCap
  constructor <;> intros <;> omega

theorem candidate_api : API candidate := by
  apply certify <;> first | decide | exact copy_invariant

theorem incumbent_api : API incumbent := by
  apply certify <;> first | decide | exact copy_invariant

theorem same_reply (s : Ring) (h : Well s) (op : Op) :
    execute incumbent s op = execute candidate s op := by
  rw [(incumbent_api.step s h op).1,(candidate_api.step s h op).1]

theorem same_history (s : Ring) (h : Well s) (ops : List Op) :
    history incumbent s ops = history candidate s ops := by
  rw [(histories _ incumbent_api s h ops).1, (histories _ candidate_api s h ops).1]

theorem teardown (ops : List Op) :
    ∃ t, lifetime incumbent ops = some t ∧ lifetime candidate ops = some t ∧
      t.ptr = none ∧ t.head = 0 ∧ t.len = 0 ∧ t.cap = 0 ∧ t.pool.live = [] ∧
      t.pool.issued = t.pool.released := by
  exact ⟨_, no_leak _ incumbent_api ops, no_leak _ candidate_api ops,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms candidate_api
#print axioms incumbent_api
#print axioms same_reply
#print axioms same_history
#print axioms teardown
#print axioms append_disjoint
#print axioms read_advance
#print axioms rounded
#print axioms store_words
#print axioms failure_preserves
#print axioms missing_free
#print axioms addr_safe
#print axioms split_safe
#print axioms copy_order
#print axioms tail_advance
end RingProof
