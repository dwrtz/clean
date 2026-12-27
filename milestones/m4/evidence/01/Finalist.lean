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


namespace Vec

-- none at the interpreter level denotes unsafe execution. A returned false
-- is an ordinary, defined result. out = none means no store to the pop output.
structure Reply where
  after : State
  ok : Bool
  out : Option Word

def no (s : State) : Reply := ⟨s, false, none⟩
def yes (s : State) : Reply := ⟨s, true, none⟩

def Sound (s : State) (r : Reply) : Prop :=
  Valid r.after ∧ (r.ok = false → r = no s)

-- The external allocator can return null or grant a fresh allocation.
-- At most one request is made per command, so one unconstrained bit suffices.
-- Semantics of guarded memcpy over initialized uint32_t cells. No call on
-- empty storage. The source and destination must denote distinct live blocks.
def relocate (p : Program) (s : State) (k : Nat) : Option (List Word) :=
  if s.len ≥ p.cutoff then
    if s.len = 0 then some []
    else if s.len = s.xs.length ∧ s.len ≤ s.cap ∧ s.len ≤ k ∧
            4*s.len ≤ 18446744073709551615 ∧ reachable s ∧ s.pool.issued ∉ s.pool.live then
      some s.xs
    else none
  else if p.tail then
    writeLoop (fun j => s.xs[j]?) p.copyStep s.cap k (s.cap+1) 0 []
  else copy p.copyStep s.xs k

def attempt (p : Program) (s : State) (k : Nat) (grant : Bool) : Option Reply :=
  if grant then
    if s.len = s.xs.length ∧ (s.len = 0 ∨ reachable s) ∧
       s.pool.issued ∉ s.pool.live ∧ 4*k ≤ 18446744073709551615 then
      let work := allocate s.pool
      match relocate p s k with
      | none => none
      | some ys =>
        match retire s.ptr p.reserveFrees work with
        | none => none
        | some pool => some (yes ⟨some s.pool.issued, s.len, k, ys, pool⟩)
    else none
  else some ⟨s, p.oomSuccess, none⟩

-- The early-release variant is a negative control. It removes the token
-- before the allocator returns, leaving a dangling header on failure.
def reserve (p : Program) (s : State) (k : Nat) (grant : Bool) : Option Reply :=
  if k ≤ s.cap then some (yes s)
  else if k > maxCap then some (no s)
  else if p.early then
    (retire s.ptr 1 s.pool).bind (fun pool => attempt p {s with pool := pool} k grant)
  else attempt p s k grant

def resizeRun (p : Program) (s : State) (k : Nat) (x : Word) (grant : Bool) : Option Reply :=
  match reserve p s k grant with
  | none => none
  | some r =>
    if r.ok then
      let t := r.after
      if t.len = t.xs.length ∧ (k ≤ t.len ∨ reachable t) then
        match fill p.fillStep t.xs k x t.cap with
        | none => none
        | some ys => some (yes {t with len := k, xs := ys})
      else none
    else some (no r.after)

def appendRun (s : State) (x : Word) : Option Reply :=
  if s.len < s.cap ∧ reachable s ∧ s.len + 1 ≤ 18446744073709551615 then
    some (yes {s with len := s.len+1, xs := s.xs ++ [x]})
  else none

def push (p : Program) (s : State) (x : Word) (grant : Bool) : Option Reply :=
  if p.refuse then some (no s)
  else if s.len = s.cap then
    if s.cap > maxCap / 2 then some (no s)
    else
      let k := if s.cap = 0 then p.initial else s.cap * p.factor
      if k ≤ 18446744073709551615 then
        match reserve p s k grant with
        | none => none
        | some r => if r.ok then appendRun r.after x else some (no r.after)
      else none
  else appendRun s x

def pop (p : Program) (s : State) : Option Reply :=
  if s.len = 0 then some ⟨s, p.popEmpty, none⟩
  else
    let i := s.len - 1
    if i < s.cap ∧ reachable s then
      match s.xs[i]? with
      | none => none
      | some x => some ⟨{s with len := i, xs := s.xs.take i}, true, some x⟩
    else none

-- Public postconditions are independent of the extracted constants, copy
-- algorithm and release commands. Capacity changes replace one whole buffer.
def move (s : State) (k : Nat) : State :=
  ⟨some s.pool.issued, s.len, k, s.xs, singleton s.pool.issued⟩

def reserveSpec (s : State) (k : Nat) (grant : Bool) : Reply :=
  if k ≤ s.cap then yes s
  else if k ≤ maxCap ∧ grant = true then yes (move s k) else no s

def resizeSpec (s : State) (k : Nat) (x : Word) (grant : Bool) : Reply :=
  let r := reserveSpec s k grant
  if r.ok then yes {r.after with len := k, xs := resized s.xs k x}
  else no s

def appended (s : State) (x : Word) : State :=
  {s with len := s.len+1, xs := s.xs ++ [x]}

def growth (cap : Nat) := if cap = 0 then 4 else 2*cap

def pushSpec (s : State) (x : Word) (grant : Bool) : Reply :=
  if s.len < s.cap then yes (appended s x)
  else if 2*s.cap ≤ maxCap ∧ grant = true then
    yes (appended (move s (growth s.cap)) x)
  else no s

def popSpec (s : State) : Reply :=
  if s.xs.isEmpty then no s
  else ⟨{s with len := s.len-1, xs := s.xs.dropLast}, true, s.xs.getLast?⟩

theorem valid_move (s : State) (h : Valid s) (k : Nat)
    (grow : s.cap < k) (bytes : k ≤ maxCap) : Valid (move s k) := by
  have room := h.space
  constructor <;> simp [move, singleton, h.initialized] <;> omega

theorem fresh (s : State) (h : Valid s) : s.pool.issued ∉ s.pool.live := by
  rw [h.ownership]
  cases hp : s.ptr with
  | none => simp
  | some q =>
    have := h.age q hp
    simp
    omega

theorem relocate_ok (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (k : Nat)
    (size : s.xs.length ≤ k) (bytes : k ≤ maxCap) :
    relocate (policy mode) s k = some s.xs := by
  have len := h.initialized
  rw [relocate]
  by_cases bulk : s.len ≥ (policy mode).cutoff
  · rw [if_pos bulk]
    by_cases z : s.len = 0
    · rw [if_pos z, List.eq_nil_of_length_eq_zero (len.trans z)]
    have own := hasOwner s h (by have := h.space; omega)
    have width : 4*s.len ≤ 18446744073709551615 := by unfold maxCap at bytes; omega
    rw [if_neg z, if_pos ⟨len.symm, h.space, by omega, width, own, fresh s h⟩]
  · rw [if_neg bulk]
    exact copy_ok inv s.xs k size bytes

theorem reserve_correct (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (k : Nat) (g : Bool) :
    reserve (policy mode) s k g = some (reserveSpec s k g) := by
  rw [reserve, reserveSpec]
  by_cases old : k ≤ s.cap
  · rw [if_pos old, if_pos old]
  rw [if_neg old, if_neg old]
  by_cases big : k > maxCap
  · simp [big, Nat.not_le_of_lt big]
  have bytes : k ≤ maxCap := by omega
  rw [if_neg big, if_neg (by simp [policy] : ¬ (policy mode).early = true), attempt]
  cases g with
  | false => simp [policy, no]
  | true =>
    have source : s.len = 0 ∨ reachable s := by
      by_cases z : s.len = 0
      · exact Or.inl z
      · exact Or.inr (hasOwner s h (by have := h.space; omega))
    have arithmetic : 4*k ≤ 18446744073709551615 := by unfold maxCap at bytes; omega
    have size : s.xs.length ≤ k := by have := h.initialized; have := h.space; omega
    simp only [↓reduceIte]
    rw [if_pos ⟨h.initialized.symm,source, fresh s h, arithmetic⟩]
    rw [relocate_ok mode inv s h k size bytes]
    simp [policy, release_after_copy s h, move, bytes]

theorem reserve_post (s : State) (h : Valid s) (k : Nat) (g : Bool) :
    let r := reserveSpec s k g
    Sound s r ∧ r.after.xs = s.xs ∧ (r.ok = true → k ≤ r.after.cap) := by
  unfold reserveSpec
  split
  · simp [Sound, yes, *]
  · split
    next cond =>
      have hv := valid_move s h k (by omega) cond.1
      exact ⟨⟨hv, by simp [yes]⟩, rfl, fun _ => Nat.le_refl _⟩
    · simp [Sound, no, h]

theorem resize_correct (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (k : Nat) (x : Word) (g : Bool) :
    resizeRun (policy mode) s k x g = some (resizeSpec s k x g) ∧ Sound s (resizeSpec s k x g) := by
  have post := reserve_post s h k g
  rw [resizeRun, reserve_correct mode inv s h, resizeSpec]
  generalize reserveSpec s k g = r at *
  rcases post with ⟨⟨hv,fail⟩,contents,room⟩
  cases ok : r.ok with
  | false =>
    have := fail ok
    subst r
    simp [no, Sound, h]
  | true =>
    have cap := room ok
    have owner : k ≤ r.after.len ∨ reachable r.after := by
      by_cases small : k ≤ r.after.len
      · exact Or.inl small
      exact Or.inr (hasOwner _ hv (by omega))
    have size : r.after.xs.length ≤ r.after.cap := by rw [hv.initialized]; exact hv.space
    have wr := fill_ok inv r.after.xs k x r.after.cap size cap hv.bytes
    simp only [ok, ↓reduceIte, policy]
    rw [if_pos ⟨hv.initialized.symm,owner⟩, wr, contents]
    refine ⟨rfl, ⟨?_,by simp [yes]⟩⟩
    exact ⟨resized_length .., cap, hv.bytes, hv.shape, hv.ownership, hv.age, hv.ledger⟩

end Vec


namespace Vec

theorem append_safe (s : State) (h : Valid s) (x : Word) (free : s.len < s.cap) :
    appendRun s x = some (yes (appended s x)) ∧ Valid (appended s x) := by
  have bound := h.bytes
  unfold maxCap at bound
  have own := hasOwner s h (by omega)
  have width : s.len + 1 ≤ 18446744073709551615 := by omega
  rw [appendRun, if_pos ⟨free,own,width⟩]
  refine ⟨rfl, ?_⟩
  exact ⟨by simp [appended, h.initialized], Nat.succ_le_of_lt free, h.bytes, h.shape,
         h.ownership, h.age, h.ledger⟩

theorem grow_bounds (c : Nat) (h : c ≤ maxCap/2) :
    c < growth c ∧ growth c ≤ maxCap ∧ growth c ≤ 18446744073709551615 := by
  unfold growth
  unfold maxCap at *
  split <;> omega

theorem push_correct (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (x : Word) (g : Bool) :
    push (policy mode) s x g = some (pushSpec s x g) ∧ Sound s (pushSpec s x g) := by
  have space := h.space
  rw [push, if_neg (by simp [policy] : ¬ (policy mode).refuse = true), pushSpec]
  by_cases full : s.len = s.cap
  · rw [if_pos full, if_neg (show ¬s.len < s.cap by omega)]
    by_cases big : s.cap > maxCap / 2
    · rw [if_pos big, if_neg (show ¬(2*s.cap ≤ maxCap ∧ g = true) by omega)]
      exact ⟨rfl, h, fun _ => rfl⟩
    rw [if_neg big]
    have small : s.cap ≤ maxCap/2 := by omega
    have twice : 2*s.cap ≤ maxCap := by omega
    rcases grow_bounds s.cap small with ⟨more, fits, rep⟩
    have mul : (if s.cap = 0 then (policy mode).initial else s.cap * (policy mode).factor) = growth s.cap := by
      simp [growth, policy, Nat.mul_comm]
    simp only [mul, if_pos rep, reserve_correct mode inv s h]
    have newCap : ¬growth s.cap ≤ s.cap := by omega
    have valid := valid_move s h (growth s.cap) more fits
    have room : (move s (growth s.cap)).len < (move s (growth s.cap)).cap :=
      Nat.lt_of_le_of_lt space more
    rcases append_safe _ valid x room with ⟨append, kept⟩
    cases g with
    | false => simp [reserveSpec, newCap, no, h, Sound]
    | true =>
      simp only [reserveSpec, if_neg newCap, fits, twice, and_self, ↓reduceIte]
      exact ⟨append, kept, by simp [yes]⟩
  · have room : s.len < s.cap := by omega
    rw [if_neg full, if_pos room]
    rcases append_safe s h x room with ⟨append, kept⟩
    exact ⟨append, kept, by simp [yes]⟩

theorem pop_correct (mode : Nat) (s : State) (h : Valid s) :
    pop (policy mode) s = some (popSpec s) ∧ Sound s (popSpec s) := by
  have size := h.initialized
  have room := h.space
  by_cases empty : s.len = 0
  · have nil : s.xs = [] := List.eq_nil_of_length_eq_zero (size.trans empty)
    simp [pop, popSpec, nil, empty, policy, Sound, no, h]
  have ne : s.xs ≠ [] := by
    intro bad
    rw [bad, List.length_nil] at size
    omega
  have read := List.getElem?_eq_getElem (show s.len - 1 < s.xs.length by omega)
  have live := hasOwner s h (by omega)
  have inside : s.len - 1 < s.cap := by omega
  rw [pop, popSpec, if_neg empty, if_neg (show ¬s.xs.isEmpty = true by simp [ne])]
  simp only [if_pos (And.intro inside live), read]
  constructor
  · simp only [List.dropLast_eq_take, List.getLast?_eq_getElem?, size, read]
  · exact ⟨⟨by simp [size], by dsimp; omega, h.bytes, h.shape,
      h.ownership, h.age, h.ledger⟩, by simp⟩

-- The result of a successful pop is the last element, and putting it back
-- onto the shortened prefix recovers the exact pre-state sequence.
theorem pop_lifo (mode : Nat) (s : State) (h : Valid s) (x : Word) (xs : List Word)
    (last : s.xs = xs ++ [x]) :
    ∃ t, pop (policy mode) s = some ⟨t,true,some x⟩ ∧ t.xs = xs ∧ t.cap = s.cap ∧ t.ptr = s.ptr := by
  rw [(pop_correct mode s h).1, popSpec]
  have ne : s.xs ≠ [] := by simp [last]
  have hx := List.getLast?_eq_some_iff.mpr (show ∃ ys, s.xs = ys ++ [x] from ⟨xs,last⟩)
  rw [if_neg (show ¬s.xs.isEmpty = true by simp [ne]), hx]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp [List.dropLast_eq_take, last]

end Vec


namespace Vec

-- The bit is consulted only on an allocation attempt. Quantifying over lists
-- covers every pattern of allocator responses and every finite client trace.
inductive Op where
  | reserve (count : Nat) (grant : Bool)
  | resize (count : Nat) (val : Word) (grant : Bool)
  | push (val : Word) (grant : Bool)
  | pop
  | destroy

def execute (p : Program) (s : State) : Op → Option Reply
  | .reserve k g => reserve p s k g
  | .resize k x g => resizeRun p s k x g
  | .push x g => push p s x g
  | .pop => pop p s
  | .destroy => (destroy p s).map yes

def post (s : State) : Op → Reply
  | .reserve k g => reserveSpec s k g
  | .resize k x g => resizeSpec s k x g
  | .push x g => pushSpec s x g
  | .pop => popSpec s
  | .destroy => yes (empty s.pool.issued)

structure API (p : Program) : Prop where
  start : ∀ e, init p (vacated e) = empty e ∧ Valid (empty e)
  step : ∀ s, Valid s → ∀ op,
    execute p s op = some (post s op) ∧ Sound s (post s op)
  close : ∀ s, Valid s → destroy p s = some (empty s.pool.issued)

theorem implementation (mode : Nat) (inv : HasCopyInvariant) : API (policy mode) := by
  refine ⟨init_correct mode, ?_, destroy_correct mode⟩
  intro s h op
  cases op with
  | reserve k g => exact ⟨reserve_correct mode inv s h k g, (reserve_post s h k g).1⟩
  | resize k x g => exact resize_correct mode inv s h k x g
  | push x g => exact push_correct mode inv s h x g
  | pop => exact pop_correct mode s h
  | destroy =>
    simp only [execute, destroy_correct mode s h, post]
    exact ⟨rfl, valid_empty _, by simp [yes]⟩

-- Sufficient rule for this restricted AST profile. All effects are fixed by
-- the recognizer except these operands and choices. The API above is independent of them.
theorem certify (p : Program)
    (len0 : p.initLen = 0) (cap0 : p.initCap = 0)
    (d : p.destroyFrees = 1) (r : p.reserveFrees = 1)
    (c : p.copyStep = 1) (f : p.fillStep = 1)
    (oom : p.oomSuccess = false) (initial : p.initial = 4) (factor : p.factor = 2)
    (popEmpty : p.popEmpty = false) (live : p.early = false)
    (prefixOnly : p.tail = false) (progress : p.refuse = false)
    (inv : HasCopyInvariant) : API p := by
  have same : p = policy p.cutoff := by
    cases p
    simp_all [policy]
  exact Eq.mpr (congrArg API same) (implementation p.cutoff inv)

def history (p : Program) : State → List Op → Option State
  | s, [] => some s
  | s, op :: rest =>
    match execute p s op with
    | none => none
    | some reply => history p reply.after rest

def reference : State → List Op → State
  | s, [] => s
  | s, op :: rest => reference (post s op).after rest

theorem histories (p : Program) (api : API p) (s : State) (h : Valid s) (ops : List Op) :
    history p s ops = some (reference s ops) ∧ Valid (reference s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons op ops ih =>
    rcases api.step s h op with ⟨step, valid, _⟩
    rw [history, step, reference]
    exact ih _ valid

def lifetime (p : Program) (ops : List Op) : Option State :=
  (history p (init p (vacated 0)) ops).bind (destroy p)

theorem no_leak (p : Program) (api : API p) (ops : List Op) :
    let t := reference (empty 0) ops
    lifetime p ops = some (empty t.pool.issued) ∧
    (empty t.pool.issued).pool.live = [] ∧
    (empty t.pool.issued).pool.released = t.pool.issued := by
  have start := api.start 0
  rcases histories p api (empty 0) start.2 ops with ⟨run, valid⟩
  dsimp only
  rw [lifetime, start.1, run]
  exact ⟨api.close _ valid, rfl, rfl⟩

theorem failed_command (p : Program) (api : API p) (s : State) (h : Valid s)
    (op : Op) (r : Reply) (run : execute p s op = some r) (failure : r.ok = false) :
    r.after = s ∧ r.out = none := by
  have correct := api.step s h op
  have eq := Option.some.inj (run.symm.trans correct.1)
  have same : r = no s := eq.trans (correct.2.2 (eq ▸ failure))
  rw [same]
  exact ⟨rfl, rfl⟩

-- Concrete allocation limit, including the full-vector growth refusal case.
theorem oversized_push (p : Program) (api : API p) (s : State) (h : Valid s)
    (full : s.len = s.cap) (large : maxCap / 2 < s.cap) (x : Word) (g : Bool) :
    execute p s (.push x g) = some (no s) := by
  rw [(api.step s h _).1, post, pushSpec, if_neg (by omega),
      if_neg (show ¬(2*s.cap ≤ maxCap ∧ g = true) by omega)]

theorem no_memory (p : Program) (api : API p) (s : State) (h : Valid s)
    (x : Word) (full : s.len = s.cap) (k : Nat) (grow : s.cap < k) :
    execute p s (.push x false) = some (no s) ∧
    execute p s (.reserve k false) = some (no s) ∧
    execute p s (.resize k x false) = some (no s) := by
  have gt : ¬k ≤ s.cap := by omega
  rw [(api.step s h _).1, (api.step s h (.reserve k false)).1,
    (api.step s h (.resize k x false)).1]
  simp [post, pushSpec, full, resizeSpec, reserveSpec, gt, no]

-- For positive-capacity successful growth, both buffers coexist during
-- copying. Counting only requested payload, c + 2c words means 12c bytes.
theorem simultaneous_payload (c : Nat) (h : c ≤ maxCap/2) :
    4 * (c + growth c) = (if c = 0 then 16 else 12*c) ∧
    growth c ≤ maxCap := by
  have b := (grow_bounds c h).2.1
  refine ⟨?_, b⟩
  unfold growth
  split <;> omega

-- Sum the requested bytes attached to the actual live IDs at each of
-- the three possible ownership states in a successful growth.
def requested (s : State) (k : Nat) (pool : Pool) : Nat :=
  (pool.live.map (fun id => if id = s.pool.issued then 4*k else 4*s.cap)).sum

theorem peak_payload (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (full : s.len = s.cap)
    (small : s.cap ≤ maxCap/2) (x : Word) :
    let k := growth s.cap
    let t := appended (move s k) x
    execute (policy mode) s (.push x true) = some (yes t) ∧
      retire s.ptr 1 (allocate s.pool) = some t.pool ∧
      [requested s k s.pool, requested s k (allocate s.pool), requested s k t.pool].foldl
        Nat.max 0 = (if s.cap = 0 then 16 else 12*s.cap) := by
  dsimp only
  have validStep := ((implementation mode inv).step s h (.push x true)).1
  rw [validStep, post, pushSpec, if_neg (by omega),
    if_pos (show 2*s.cap ≤ maxCap ∧ true = true from ⟨by omega,rfl⟩)]
  refine ⟨rfl, release_after_copy s h, ?_⟩
  cases hp : s.ptr with
  | none =>
    have z := h.shape.mp hp
    simp [requested, allocate, move, appended, singleton, h.ownership, hp, z, growth]
  | some p =>
    have older := h.age p hp
    have nz : s.cap ≠ 0 := fun z => by have := h.shape.mpr z; simp [hp] at this
    simp [requested, allocate, move, appended, singleton, h.ownership, hp,
          Nat.ne_of_lt older, growth, nz]
    omega

end Vec

namespace Vec

def incumbent : Program := ⟨0, 0, 1, 1, 1, 1, false, 4, 2, false, 18446744073709551615, false, false, false⟩
def candidate : Program := ⟨0, 0, 1, 1, 1, 1, false, 4, 2, false, 18446744073709551615, false, false, false⟩

theorem copy_invariant : HasCopyInvariant := by
  refine ⟨fun i k cap => i ≤ k ∧ k ≤ cap ∧ cap ≤ maxCap, ?_⟩
  unfold SafeInvariant maxCap
  constructor <;> intros <;> omega

theorem candidate_api : API candidate := by
  apply certify <;> first | decide | exact copy_invariant

theorem incumbent_api : API incumbent := by
  apply certify <;> first | decide | exact copy_invariant

theorem same_reply (s : State) (h : Valid s) (op : Op) :
    execute incumbent s op = execute candidate s op := by
  rw [(incumbent_api.step s h op).1, (candidate_api.step s h op).1]

theorem same_history (s : State) (h : Valid s) (ops : List Op) :
    history incumbent s ops = history candidate s ops := by
  rw [(histories _ incumbent_api s h ops).1, (histories _ candidate_api s h ops).1]

theorem teardown (ops : List Op) :
    ∃ t, lifetime incumbent ops = some t ∧ lifetime candidate ops = some t ∧
      t.ptr = none ∧ t.len = 0 ∧ t.cap = 0 ∧ t.pool.live = [] ∧
      t.pool.issued = t.pool.released := by
  exact ⟨_, (no_leak _ incumbent_api ops).1, (no_leak _ candidate_api ops).1,
    rfl, rfl, rfl, rfl, rfl⟩

#print axioms candidate_api
#print axioms incumbent_api
#print axioms same_reply
#print axioms same_history
#print axioms teardown
#print axioms failed_command
#print axioms no_memory
#print axioms oversized_push
#print axioms peak_payload
end Vec
