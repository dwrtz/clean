import Std

/-!
The arena is fixed for a translation and reset between functions. The
contents of unused slots are arbitrary. The only reads go through `get`,
and an append initializes the entire record before publishing a larger
prefix. A walk observes an immutable arena. Its events record the index
given to the callback and the phase (entry, then after each child).
-/
namespace CLean.Arena

structure Record where
  op : UInt16
  value : UInt64
  condition : UInt8
  arity : UInt8
  x : UInt32
  y : UInt32
  z : UInt32
  deriving Repr, DecidableEq

structure State (cap : Nat) where
  used : UInt32
  nodes : Fin cap → Record

def Capacity (cap : Nat) : Prop := 0 < cap ∧ cap < 2^32

/-- Only active child slots constrain an append. Each child must have
already been published when the parent is appended. -/
def Record.Valid (n : Record) (i : Nat) : Prop :=
  n.arity.toNat ≤ 3 ∧ (1 ≤ n.arity.toNat → n.x.toNat < i) ∧
  (2 ≤ n.arity.toNat → n.y.toNat < i) ∧ (3 ≤ n.arity.toNat → n.z.toNat < i)

instance (n : Record) (i : Nat) : Decidable (n.Valid i) := by
  unfold Record.Valid
  infer_instance

variable {cap : Nat}

def Valid (s : State cap) : Prop :=
  s.used.toNat ≤ cap ∧ ∀ j : Fin cap, j.val < s.used.toNat → (s.nodes j).Valid j.val

def reset (s : State cap) : State cap := { s with used := 0 }

theorem reset_valid (s : State cap) : Valid (reset s) := by
  simp [Valid, reset]

def permittedGet (s : State cap) (i : Nat) : Prop :=
  s.used.toNat ≤ cap ∧ i < s.used.toNat

instance (s : State cap) (i : Nat) : Decidable (permittedGet s i) := by
  unfold permittedGet
  infer_instance

def get (s : State cap) (i : Nat) : Option Record :=
  if h : permittedGet s i then some (s.nodes ⟨i, Nat.lt_of_lt_of_le h.2 h.1⟩)
  else none

/-- An oversized used count fails. No read falls outside storage
or in the unused suffix. -/
theorem get_safe {s : State cap} {i : Nat} {n : Record} (h : get s i = some n) :
    permittedGet s i ∧ i < cap ∧ ∃ j : Fin cap, j.val = i ∧ s.nodes j = n := by
  unfold get at h
  split at h
  · next ok =>
    have inside := Nat.lt_of_lt_of_le ok.2 ok.1
    exact ⟨ok, inside, ⟨i, inside⟩, rfl, Option.some.inj h⟩
  · contradiction

theorem get_none {s : State cap} {i : Nat} (h : ¬ permittedGet s i) :
    get s i = none := by simp [get, h]

def permittedStore (s : State cap) (n : Record) : Prop :=
  s.used.toNat < cap ∧ n.Valid s.used.toNat

instance (s : State cap) (n : Record) : Decidable (permittedStore s n) := by
  unfold permittedStore
  infer_instance

def store (s : State cap) (n : Record) : Nat × State cap :=
  if permittedStore s n then
    (s.used.toNat, ⟨s.used + 1, fun j => if j.val = s.used.toNat then n else s.nodes j⟩)
  else (cap, s)

/-- Exact frame condition for all slots, including unaffected unused ones.
A failed store returns the out-of-range sentinel and changes nothing. -/
def StoreSafe (s : State cap) (n : Record) (r : Nat × State cap) : Prop :=
  (¬ permittedStore s n ∧ r = (cap, s)) ∨
  (permittedStore s n ∧ r.1 = s.used.toNat ∧ r.1 < cap ∧
    r.2.used.toNat = s.used.toNat + 1 ∧
    ∀ j : Fin cap, r.2.nodes j = if j.val = s.used.toNat then n else s.nodes j)

theorem store_safe (hc : Capacity cap) (s : State cap) (n : Record) :
    StoreSafe s n (store s n) := by
  unfold store
  split
  next ok =>
    refine .inr ⟨ok, rfl, ok.1, ?_, fun _ => rfl⟩
    change (s.used + 1).toNat = s.used.toNat + 1
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ok.1) hc.2
  next bad => exact .inl ⟨bad, rfl⟩

theorem store_preserves (hc : Capacity cap) {s : State cap} (hs : Valid s) (n : Record) :
    Valid (store s n).2 := by
  rcases store_safe hc s n with ⟨_, eq⟩ | ⟨ok, _, _, count, slots⟩
  · rw [eq]
    exact hs
  · constructor
    · rw [count]
      exact ok.1
    · intro j hj
      rw [count] at hj
      rw [slots]
      split
      · next eq => rw [eq]; exact ok.2
      · exact hs.2 j (by omega)

theorem store_read (hc : Capacity cap) {s : State cap} {n : Record}
    (h : permittedStore s n) : get (store s n).2 (store s n).1 = some n := by
  rcases store_safe hc s n with ⟨bad, _⟩ | ⟨_, idx, _, count, slots⟩
  · contradiction
  · rw [idx]
    have p : permittedGet (store s n).2 s.used.toNat := by
      rw [permittedGet, count]
      exact ⟨h.1, Nat.lt_succ_self _⟩
    simp [get, p, slots]

abbrev Event := Nat × Nat

structure Result where
  ok : Bool
  events : List Event
  deriving Repr, DecidableEq

def failed : Result := ⟨false, []⟩

/-- On error retain the emitted prefix, including events in a failing
subtree. Emit the parent's next phase only after a successful return. -/
def Result.resume (r : Result) (i phase : Nat) (child : Unit → Result) : Result :=
  if r.ok then
    let c := child ()
    ⟨c.ok, r.events ++ c.events ++ if c.ok then [(i, phase)] else []⟩
  else r

def children (i : Nat) (n : Record) (visit : Nat → Result) : Result :=
  let entry : Result := ⟨true, [(i, 0)]⟩
  let a := if 1 ≤ n.arity.toNat then entry.resume i 1 (fun _ => visit n.x.toNat) else entry
  let b := if 2 ≤ n.arity.toNat then a.resume i 2 (fun _ => visit n.y.toNat) else a
  if 3 ≤ n.arity.toNat then b.resume i 3 (fun _ => visit n.z.toNat) else b

/-- The limit strictly decreases on every call, even for malformed input.
A caller may use capacity or the published size as the initial limit. -/
def walk (s : State cap) (i limit : Nat) : Result :=
  if i < limit then
    match get s i with
    | none => failed
    | some n =>
      if n.arity.toNat ≤ 3 then children i n (fun child => walk s child i)
      else failed
  else failed
termination_by limit
decreasing_by omega

theorem walk_rank (s : State cap) {i limit : Nat} (h : limit ≤ i) :
    walk s i limit = failed := by
  rw [walk, if_neg (Nat.not_lt.mpr h)]

def EventSafe (s : State cap) (limit : Nat) (e : Event) : Prop :=
  e.1 < limit ∧ e.1 < cap ∧ e.1 < s.used.toNat ∧
    ∃ n, get s e.1 = some n ∧ e.2 ≤ n.arity.toNat ∧ n.arity.toNat ≤ 3

def Safe (s : State cap) (limit : Nat) (r : Result) : Prop :=
  ∀ e ∈ r.events, EventSafe s limit e

private theorem safe_failed (s : State cap) (limit : Nat) : Safe s limit failed := by
  simp [Safe, failed]

private theorem Safe.weaken {s : State cap} {l m : Nat} {r : Result}
    (h : Safe s l r) (hm : l < m) : Safe s m r := by
  intro e he
  exact ⟨Nat.lt_trans (h e he).1 hm, (h e he).2⟩

private theorem safe_child {s : State cap} {limit i k arity : Nat}
    {r : Result} {child : Unit → Result} (hr : Safe s limit r)
    (hc : Safe s limit (child ())) (hp : k ≤ arity → EventSafe s limit (i, k)) :
    Safe s limit (if k ≤ arity then r.resume i k child else r) := by
  split
  next active =>
    intro e he
    unfold Result.resume at he
    split at he
    · simp only [List.mem_append] at he
      rcases he with (a | b) | c
      · exact hr e a
      · exact hc e b
      · split at c
        · rw [List.mem_singleton] at c
          exact c.symm ▸ hp active
        · contradiction
    · exact hr e he
  next => exact hr

/-- Every observable callback refers to a live, in-bounds node and a
valid phase. This covers partial traces and does not assume a valid DAG. -/
theorem walk_safe (s : State cap) (i limit : Nat) : Safe s limit (walk s i limit) := by
  induction limit using Nat.strongRecOn generalizing i with
  | ind limit ih =>
    rw [walk]
    split
    next hl =>
      split
      · exact safe_failed _ _
      next n hr =>
        split
        next ha =>
          have entry (k : Nat) (hk : k ≤ n.arity.toNat) : EventSafe s limit (i, k) :=
            ⟨hl, (get_safe hr).2.1, (get_safe hr).1.2, n, hr, hk, ha⟩
          have recSafe (j : Nat) := (ih i hl j).weaken hl
          unfold children
          refine safe_child (safe_child (safe_child ?_ (recSafe _) (entry 1))
            (recSafe _) (entry 2)) (recSafe _) (entry 3)
          intro e he
          exact (List.mem_singleton.mp he).symm ▸ entry 0 (Nat.zero_le _)
        next => exact safe_failed _ _
    next => exact safe_failed _ _

theorem children_ok (i : Nat) (n : Record) (visit : Nat → Result) :
    (children i n visit).ok = true ↔
      (1 ≤ n.arity.toNat → (visit n.x.toNat).ok = true) ∧
      (2 ≤ n.arity.toNat → (visit n.y.toNat).ok = true) ∧
      (3 ≤ n.arity.toNat → (visit n.z.toNat).ok = true) := by
  have resume_ok (r : Result) (k : Nat) (f : Unit → Result) :
      (if k ≤ n.arity.toNat then r.resume i k f else r).ok = true ↔
        r.ok = true ∧ (k ≤ n.arity.toNat → (f ()).ok = true) := by
    by_cases h : k ≤ n.arity.toNat
    · cases he : r.ok <;> simp [Result.resume, h, he]
    · simp [h]
  simp only [children, resume_ok, true_and, and_assoc]

/-- Validity of the live prefix ensures *all* recursive visits succeed,
for any initialized root index below the initial limit. -/
theorem walk_complete {s : State cap} (hs : Valid s) {i limit : Nat}
    (hi : i < s.used.toNat) (hl : i < limit) : (walk s i limit).ok = true := by
  induction limit using Nat.strongRecOn generalizing i with
  | ind limit ih =>
    let j : Fin cap := ⟨i, Nat.lt_of_lt_of_le hi hs.1⟩
    have hv : (s.nodes j).Valid i := hs.2 j hi
    have read : get s i = some (s.nodes j) := by
      rw [get, dif_pos (show permittedGet s i from ⟨hs.1, hi⟩)]
    rw [walk, if_pos hl, read]
    simp only [if_pos hv.1, children_ok]
    have sub {k : Nat} (hk : k < i) := ih i hl (Nat.lt_trans hk hi) hk
    exact ⟨fun h => sub (hv.2.1 h), fun h => sub (hv.2.2.1 h), fun h => sub (hv.2.2.2 h)⟩

/-- The required callback protocol, independent of the walk implementation.
Each successful subtree emits the entry phase and exactly one return
phase per child. Children occur in x, y, z order and have smaller indices. -/
inductive Trace (s : State cap) : Nat → List Event → Prop where
  | leaf {i n} (read : get s i = some n) (arity : n.arity.toNat = 0) :
      Trace s i [(i, 0)]
  | unary {i n xs} (read : get s i = some n) (arity : n.arity.toNat = 1)
      (lx : n.x.toNat < i) (x : Trace s n.x.toNat xs) :
      Trace s i ([(i, 0)] ++ xs ++ [(i, 1)])
  | binary {i n xs ys} (read : get s i = some n) (arity : n.arity.toNat = 2)
      (lx : n.x.toNat < i) (x : Trace s n.x.toNat xs)
      (ly : n.y.toNat < i) (y : Trace s n.y.toNat ys) :
      Trace s i ([(i, 0)] ++ xs ++ [(i, 1)] ++ ys ++ [(i, 2)])
  | ternary {i n xs ys zs} (read : get s i = some n) (arity : n.arity.toNat = 3)
      (lx : n.x.toNat < i) (x : Trace s n.x.toNat xs)
      (ly : n.y.toNat < i) (y : Trace s n.y.toNat ys)
      (lz : n.z.toNat < i) (z : Trace s n.z.toNat zs) :
      Trace s i ([(i, 0)] ++ xs ++ [(i, 1)] ++ ys ++ [(i, 2)] ++ zs ++ [(i, 3)])

private theorem rank_of_success {s : State cap} {i limit : Nat}
    (h : (walk s i limit).ok = true) : i < limit := by
  apply Nat.lt_of_not_ge
  intro hle
  rw [walk_rank s hle] at h
  contradiction

theorem walk_trace {s : State cap} {i limit : Nat} (h : (walk s i limit).ok = true) :
    Trace s i (walk s i limit).events := by
  induction limit using Nat.strongRecOn generalizing i with
  | ind limit ih =>
    have hl := rank_of_success h
    rw [walk, if_pos hl] at h ⊢
    cases hr : get s i with
    | none => rw [hr] at h; contradiction
    | some n =>
      rw [hr] at h
      have ha : n.arity.toNat ≤ 3 := by
        apply Decidable.byContradiction
        intro bad
        simp [bad, failed] at h
      simp only [if_pos ha] at h ⊢
      obtain ⟨ox, oy, oz⟩ := (children_ok i n (fun j => walk s j i)).mp h
      have arities : n.arity.toNat = 0 ∨ n.arity.toNat = 1 ∨
          n.arity.toNat = 2 ∨ n.arity.toNat = 3 := by omega
      rcases arities with ar | ar | ar | ar
      · simpa [children, ar] using Trace.leaf hr ar
      · have hx := ox (by omega)
        simpa [children, ar, Result.resume, hx] using
          Trace.unary hr ar (rank_of_success hx) (ih i hl hx)
      · have hx := ox (by omega)
        have hy := oy (by omega)
        simpa [children, ar, Result.resume, hx, hy] using
          Trace.binary hr ar (rank_of_success hx) (ih i hl hx)
            (rank_of_success hy) (ih i hl hy)
      · have hx := ox (by omega)
        have hy := oy (by omega)
        have hz := oz (by omega)
        simpa [children, ar, Result.resume, hx, hy, hz] using
          Trace.ternary hr ar (rank_of_success hx) (ih i hl hx)
            (rank_of_success hy) (ih i hl hy) (rank_of_success hz) (ih i hl hz)

/-- Appending a node preserves reads of the entire old prefix. -/
theorem store_prefix (hc : Capacity cap) (s : State cap) (n : Record) {i : Nat}
    (hi : i < s.used.toNat) : get (store s n).2 i = get s i := by
  rcases store_safe hc s n with ⟨_, eq⟩ | ⟨ok, _, _, count, slots⟩
  · rw [eq]
  · have hs : permittedGet s i := ⟨Nat.le_of_lt ok.1, hi⟩
    have ht : permittedGet (store s n).2 i := by
      rw [permittedGet, count]
      exact ⟨ok.1, Nat.lt_succ_of_lt hi⟩
    simp [get, hs, ht, slots, Nat.ne_of_lt hi]

/-- A parent append cannot change any previously constructed subtree.
Even the outcome and emitted prefix of a failed walk are stable. -/
theorem walk_stable (hc : Capacity cap) (s : State cap) (n : Record) {i limit : Nat}
    (hi : i < s.used.toNat) : walk (store s n).2 i limit = walk s i limit := by
  induction limit using Nat.strongRecOn generalizing i with
  | ind limit ih =>
    rw [walk, walk.eq_1 s i limit]
    by_cases hl : i < limit
    · have sub : (fun j => walk (store s n).2 j i) = fun j => walk s j i := by
        funext j
        by_cases hj : j < i
        · exact ih i hl (Nat.lt_trans hj hi)
        · rw [walk_rank _ (Nat.not_lt.mp hj), walk_rank _ (Nat.not_lt.mp hj)]
      rw [store_prefix hc s n hi, sub]
    · simp [hl]

end CLean.Arena
