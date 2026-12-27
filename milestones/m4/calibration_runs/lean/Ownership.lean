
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
