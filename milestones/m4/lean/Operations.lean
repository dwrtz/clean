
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
