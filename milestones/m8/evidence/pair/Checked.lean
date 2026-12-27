import Std

namespace CL

-- Clients supply states whose scalar inputs and initialized buffer elements
-- are unsigned 64-bit values. Sizes count words. Each buffer argument denotes
-- independent caller-owned storage, with no invalidation during a call.
def maxWord : Nat := 18446744073709551615

structure Buf where
  size : Nat
  data : Nat → Nat

def Buf.put (b : Buf) (i x : Nat) : Buf :=
  { b with data := fun j => if j = i then x else b.data j }

@[simp] theorem Buf.put_size (b : Buf) (i x : Nat) :
    (b.put i x).size = b.size := rfl

@[simp] theorem Buf.put_same (b : Buf) (i x : Nat) :
    (b.put i x).data i = x := by simp [Buf.put]

@[simp] theorem Buf.put_other (b : Buf) (i x j : Nat) (h : j ≠ i) :
    (b.put i x).data j = b.data j := by simp [Buf.put, h]

theorem Buf.put_preserves (b : Buf) (i x : Nat)
    (hb : ∀ j, j < b.size → b.data j ≤ maxWord) (hx : x ≤ maxWord) :
    ∀ j, j < (b.put i x).size → (b.put i x).data j ≤ maxWord := by
  intro j hj
  by_cases h : j = i
  · simpa [h] using hx
  · rw [Buf.put_other _ _ _ _ h]
    exact hb j hj

-- Expressions are side-effect free. A failed check propagates through all
-- evaluated operands. A skipped branch or short-circuited operand is unevaluated.
abbrev Expr (S α : Type) := S → Option α

-- Outer none is a failed check or exhausted fuel. Inner none is fallthrough,
-- and inner some is an early or final return. Only loops consume fuel.
abbrev Cmd (S R : Type) := Nat → S → Option (S × Option R)

variable {S R α : Type}

def lit (x : α) : Expr S α := fun _ => some x
def get (f : S → α) : Expr S α := fun s => some (f s)

def load (f : S → Buf) (i : Expr S Nat) : Expr S Nat := fun s => do
  let j ← i s
  if j < (f s).size then some ((f s).data j) else none

-- Reject unsigned wrap even when a C implementation would define it.
def add (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if x + y ≤ maxWord then some (x + y) else none

def sub (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y ≤ x then some (x - y) else none

def mul (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if x * y ≤ maxWord then some (x * y) else none

def udiv (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y = 0 then none else some (x / y)

def umod (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y = 0 then none else some (x % y)

def lt (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) < (← b s))

def le (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≤ (← b s))

def gt (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) > (← b s))

def ge (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≥ (← b s))

def eq (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) = (← b s))

def ne (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≠ (← b s))

def both (a b : Expr S Bool) : Expr S Bool := fun s => do
  if ← a s then b s else some false

def either (a b : Expr S Bool) : Expr S Bool := fun s => do
  if ← a s then some true else b s

def neg (a : Expr S Bool) : Expr S Bool := fun s => do
  return !(← a s)

def skip : Cmd S R := fun _ s => some (s, none)

def assign (f : S → Nat → S) (x : Expr S Nat) : Cmd S R := fun _ s => do
  let v ← x s
  some (f s v, none)

def store (f : S → Buf) (update : S → Buf → S) (i v : Expr S Nat) : Cmd S R :=
  fun _ s => do
    let j ← i s
    let x ← v s
    if j < (f s).size then some (update s ((f s).put j x), none) else none

def ret (x : Expr S R) : Cmd S R := fun _ s => do
  let v ← x s
  some (s, some v)

def seq (a b : Cmd S R) : Cmd S R := fun fuel s => do
  let (t, r) ← a fuel s
  match r with
  | none => b fuel t
  | some v => some (t, some v)

def branch (c : Expr S Bool) (yes no : Cmd S R) : Cmd S R := fun fuel s => do
  if ← c s then yes fuel s else no fuel s

-- Fuel bounds nesting and repeated guard evaluations. Sequential commands
-- receive the same budget, so a proof can pick any common sufficient bound.
def loop (c : Expr S Bool) (body : Cmd S R) : Cmd S R
  | 0, _ => none
  | f+1, s => do
    if ← c s then
      let (t, r) ← body f s
      match r with
      | none => loop c body f t
      | some v => some (t, some v)
    else some (s, none)

def Total (program : Cmd S R) (s : S) (post : S → R → Prop) : Prop :=
  ∃ fuel t r, program fuel s = some (t, some r) ∧ post t r

theorem seq_continue {a b : Cmd S R} {fuel : Nat} {s t : S}
    (h : a fuel s = some (t, none)) : seq a b fuel s = b fuel t := by
  simp [seq, h]

theorem seq_return {a b : Cmd S R} {fuel : Nat} {s t : S} {r : R}
    (h : a fuel s = some (t, some r)) : seq a b fuel s = some (t, some r) := by
  simp [seq, h]

theorem seq_fail {a b : Cmd S R} {fuel : Nat} {s : S}
    (h : a fuel s = none) : seq a b fuel s = none := by
  simp [seq, h]

theorem total_seq {a b : Cmd S R} {s t : S} {post : S → R → Prop}
    (h : ∀ fuel, a fuel s = some (t, none)) (k : Total b t post) :
    Total (seq a b) s post := by
  obtain ⟨fuel, u, v, run, ok⟩ := k
  exact ⟨fuel, u, v, (seq_continue (h fuel)).trans run, ok⟩

theorem total_ret {x : Expr S R} {s : S} {v : R} {post : S → R → Prop}
    (h : x s = some v) (ok : post s v) : Total (ret x) s post := by
  exact ⟨0, s, v, by simp [ret, h], ok⟩

-- An invariant ensures defined guard evaluation and a safe body step.
-- A strictly decreasing natural measure bounds the number of true guards.
-- The extra unit of fuel permits the final false guard evaluation.
theorem loop_ok (c : Expr S Bool) (body : Cmd S R) (inv : S → Prop) (measure : S → Nat)
    (guard : ∀ s, inv s → ∃ b, c s = some b)
    (step : ∀ s, inv s → c s = some true → ∀ f, measure s ≤ f →
      ∃ t, body f s = some (t, none) ∧ inv t ∧ measure t < measure s)
    (s : S) (initial : inv s) (fuel : Nat) (enough : measure s < fuel) :
    ∃ t, loop c body fuel s = some (t, none) ∧ inv t ∧ c t = some false := by
  induction fuel generalizing s with
  | zero => omega
  | succ f ih =>
    obtain ⟨b, test⟩ := guard s initial
    cases b with
    | false => exact ⟨s, by simp [loop, test], initial, test⟩
    | true =>
      obtain ⟨t, bodyRun, preserved, decreased⟩ := step s initial test f (by omega)
      obtain ⟨u, nextRun, finalInv, done⟩ := ih t preserved (by omega)
      exact ⟨u, by simp [loop, test, bodyRun, nextRun], finalInv, done⟩

theorem total_loop (c : Expr S Bool) (body rest : Cmd S R) (inv : S → Prop)
    (measure : S → Nat) (post : S → R → Prop)
    (guard : ∀ s, inv s → ∃ b, c s = some b)
    (step : ∀ s, inv s → c s = some true → ∀ f, measure s ≤ f →
      ∃ t, body f s = some (t, none) ∧ inv t ∧ measure t < measure s)
    (finish : ∀ t, inv t → c t = some false → ∀ f,
      ∃ u r, rest f t = some (u, some r) ∧ post u r)
    (s : S) (initial : inv s) : Total (seq (loop c body) rest) s post := by
  let fuel := measure s + 1
  obtain ⟨t, run, ok, done⟩ := loop_ok c body inv measure guard step s initial fuel (Nat.lt_succ_self _)
  obtain ⟨u, r, finalRun, hp⟩ := finish t ok done fuel
  exact ⟨fuel, u, r, (seq_continue run).trans finalRun, hp⟩

end CL


namespace CL

def Buf.ok (b : Buf) : Prop :=
  b.size ≤ maxWord / 8 ∧ ∀ i, i < b.size → b.data i ≤ maxWord

theorem Buf.ok_put {b : Buf} (h : b.ok) (i : Nat) {x : Nat} (hx : x ≤ maxWord) :
    (b.put i x).ok := ⟨h.1, Buf.put_preserves b i x h.2 hx⟩

def Meets {S R : Type} (post : S → R → Prop) : Option (S × Option R) → Prop
  | some (s, some r) => post s r
  | _ => False

theorem total0 {S R : Type} {c : Cmd S R} {s : S} {post : S → R → Prop}
    (h : Meets post (c 0 s)) : Total c s post := by
  generalize e : c 0 s = result at h
  rcases result with _ | ⟨t, _ | r⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨0, t, r, e, h⟩

end CL


namespace CL

def Buf.zero (n : Nat) : Buf := ⟨n, fun _ => 0⟩

-- Copy into distinct storage. The part beyond n keeps its previous values.
def Buf.copyPrefix (dst src : Buf) (n : Nat) : Buf :=
  ⟨dst.size, fun j => if j < n then src.data j else dst.data j⟩

@[simp] theorem Buf.zero_size (n : Nat) : (Buf.zero n).size = n := rfl
@[simp] theorem Buf.zero_data (n i : Nat) : (Buf.zero n).data i = 0 := rfl

@[simp] theorem Buf.copyPrefix_size (dst src : Buf) (n : Nat) :
    (dst.copyPrefix src n).size = dst.size := rfl

@[simp] theorem Buf.copyPrefix_data (dst src : Buf) (n i : Nat) :
    (dst.copyPrefix src n).data i = if i < n then src.data i else dst.data i := rfl

theorem Buf.zero_ok {n : Nat} (hn : n ≤ maxWord / 8) : (Buf.zero n).ok :=
  ⟨hn, fun _ _ => Nat.zero_le _⟩

theorem Buf.copyPrefix_ok {dst src : Buf} (hd : dst.ok) (hs : src.ok)
    {n : Nat} (hn : n ≤ src.size) : (dst.copyPrefix src n).ok := by
  refine ⟨hd.1, ?_⟩
  intro i hi
  rw [Buf.copyPrefix_data]
  split
  · exact hs.2 i (by omega)
  · exact hd.2 i hi

-- The counters are mathematical allocation generations, unrelated to machine
-- addresses. A released pointer remains unusable even if its address is reused.
-- The empty buffer represents NULL. The dead flag distinguishes a dangling
-- owner slot from a live slot containing NULL.
structure Heap where
  issued : Nat
  released : Nat
  buf : Buf
  tmp : Option Buf := none
  dead : Bool := false

namespace Heap

def closed (h : Heap) : Prop :=
  h.dead = false ∧ h.tmp = none ∧
  h.issued = h.released + (if h.buf.size = 0 then 0 else 1)

def ok (h : Heap) : Prop := h.closed ∧ h.buf.ok

def generation (h : Heap) : Nat := if h.buf.size = 0 then 0 else h.released + 1

-- Check the request on both allocation outcomes. A failed allocation leaves
-- the heap unchanged. A second live temporary is never overwritten.
def alloc (h : Heap) (permit : Bool) (n : Nat) : Option Heap :=
  match h.tmp with
  | some _ => none
  | none =>
    if 0 < n ∧ n ≤ maxWord / 8 then
      if permit then some {h with issued := h.issued + 1, tmp := some (Buf.zero n)}
      else some h
    else none

def free (h : Heap) : Option Heap :=
  if h.dead then none
  else if h.buf.size = 0 then some h
  else some {h with released := h.released + 1, buf := Buf.zero 0, dead := true}

def clear (h : Heap) : Option Heap :=
  if h.buf.size = 0 then some {h with buf := Buf.zero 0, dead := false}
  else none

def install (h : Heap) : Option Heap :=
  match h.tmp with
  | none => none
  | some b =>
    if h.buf.size = 0 then some {h with buf := b, tmp := none, dead := false}
    else none

def copy (h : Heap) (n : Nat) : Option Heap :=
  match h.tmp with
  | none => none
  | some b =>
    if h.dead = false ∧ n ≤ h.buf.size ∧ n ≤ b.size then
      some {h with tmp := some (b.copyPrefix h.buf n)}
    else none

def borrow (h : Heap) : Option Nat :=
  if h.dead then none else some h.generation

def read (h : Heap) (id i : Nat) : Option Nat :=
  if h.dead = false ∧ id = h.generation ∧ i < h.buf.size then some (h.buf.data i)
  else none

def load (h : Heap) (i : Nat) : Option Nat :=
  if h.dead = false ∧ i < h.buf.size then some (h.buf.data i) else none

def store (h : Heap) (i x : Nat) : Option Heap :=
  if h.dead = false ∧ i < h.buf.size then some {h with buf := h.buf.put i x}
  else none

def freshLoad (h : Heap) (i : Nat) : Option Nat :=
  match h.tmp with
  | none => none
  | some b => if i < b.size then some (b.data i) else none

def freshStore (h : Heap) (i x : Nat) : Option Heap :=
  match h.tmp with
  | none => none
  | some b => if i < b.size then some {h with tmp := some (b.put i x)} else none

variable {h : Heap} {b : Buf} {n i : Nat}

@[simp] theorem alloc_denied (ht : h.tmp = none) (hn : 0 < n) (hb : n ≤ maxWord / 8) :
    h.alloc false n = some h := by simp [alloc, ht, hn, hb]

@[simp] theorem alloc_permitted (ht : h.tmp = none) (hn : 0 < n) (hb : n ≤ maxWord / 8) :
    h.alloc true n = some {h with issued := h.issued + 1, tmp := some (Buf.zero n)} := by
  simp [alloc, ht, hn, hb]

@[simp] theorem free_null (hd : h.dead = false) (hs : h.buf.size = 0) :
    h.free = some h := by simp [free, hd, hs]

@[simp] theorem free_live (hd : h.dead = false) (hs : h.buf.size ≠ 0) :
    h.free = some {h with released := h.released + 1, buf := Buf.zero 0, dead := true} := by
  simp [free, hd, hs]

@[simp] theorem free_dead (hd : h.dead = true) : h.free = none := by simp [free, hd]

@[simp] theorem clear_empty (hs : h.buf.size = 0) :
    h.clear = some {h with buf := Buf.zero 0, dead := false} := by simp [clear, hs]

@[simp] theorem install_ready (ht : h.tmp = some b) (hs : h.buf.size = 0) :
    h.install = some {h with buf := b, tmp := none, dead := false} := by
  simp [install, ht, hs]

@[simp] theorem copy_ready (hd : h.dead = false) (ht : h.tmp = some b)
    (hs : n ≤ h.buf.size) (hb : n ≤ b.size) :
    h.copy n = some {h with tmp := some (b.copyPrefix h.buf n)} := by
  simp [copy, hd, ht, hs, hb]

@[simp] theorem borrow_live (hd : h.dead = false) : h.borrow = some h.generation := by
  simp [borrow, hd]

@[simp] theorem read_current (hd : h.dead = false) (hi : i < h.buf.size) :
    h.read h.generation i = some (h.buf.data i) := by simp [read, hd, hi]

@[simp] theorem load_live (hd : h.dead = false) (hi : i < h.buf.size) :
    h.load i = some (h.buf.data i) := by simp [load, hd, hi]

@[simp] theorem store_live (hd : h.dead = false) (hi : i < h.buf.size) (x : Nat) :
    h.store i x = some {h with buf := h.buf.put i x} := by simp [store, hd, hi]

theorem freshLoad_ready (ht : h.tmp = some b) (hi : i < b.size) :
    h.freshLoad i = some (b.data i) := by simp [freshLoad, ht, hi]

theorem freshStore_ready (ht : h.tmp = some b) (hi : i < b.size) (x : Nat) :
    h.freshStore i x = some {h with tmp := some (b.put i x)} := by
  simp [freshStore, ht, hi]

-- Stable boundary states and the two canonical ways to finish a release.
theorem closed.count (hc : h.closed) :
    h.issued = h.released + (if h.buf.size = 0 then 0 else 1) := hc.2.2

theorem closed.live (hc : h.closed) (hs : h.buf.size ≠ 0) :
    h.issued = h.released + 1 := by simpa [hs] using hc.count

theorem closed.empty (hc : h.closed) (hs : h.buf.size = 0) :
    h.issued = h.released := by simpa [hs] using hc.count

theorem free_then_clear (hc : h.closed) :
    h.free.bind clear = some ⟨h.issued, h.issued, Buf.zero 0, none, false⟩ := by
  by_cases hs : h.buf.size = 0
  · simp [free, clear, hc.1, hs, hc.2.1, hc.empty hs]
  · simp [free, clear, hc.1, hs, hc.2.1, hc.live hs]

theorem free_then_install (hc : h.closed) (fresh : Buf) :
    (free {h with issued := h.issued + 1, tmp := some fresh}).bind install =
      some ⟨h.issued + 1, h.issued, fresh, none, false⟩ := by
  by_cases hs : h.buf.size = 0
  · simp [free, install, hc.1, hs, hc.empty hs]
  · simp [free, install, hc.1, hs, hc.live hs]

@[simp] theorem empty_ok (epoch : Nat) :
    (Heap.mk epoch epoch (Buf.zero 0) none false).ok := by
  exact ⟨by simp [closed], Buf.zero_ok (Nat.zero_le _)⟩

theorem installed_ok (epoch : Nat) (hb : b.ok) (pos : 0 < b.size) :
    (Heap.mk (epoch + 1) epoch b none false).ok := by
  exact ⟨by simp [closed, Nat.ne_of_gt pos], hb⟩

theorem destroyed {t : Heap} (hc : h.closed) (run : h.free.bind clear = some t) :
    t.ok ∧ t.issued = h.issued ∧ t.issued = t.released ∧ t.buf.size = 0 := by
  rw [free_then_clear hc] at run
  cases run
  exact ⟨empty_ok _, rfl, rfl, rfl⟩

theorem replaced {t : Heap} (hc : h.closed) (hb : b.ok) (pos : 0 < b.size)
    (run : (free {h with issued := h.issued + 1, tmp := some b}).bind install = some t) :
    t.ok ∧ t.issued = h.issued + 1 ∧ t.released = h.issued ∧ t.buf = b := by
  rw [free_then_install hc] at run
  cases run
  exact ⟨installed_ok _ hb pos, rfl, rfl, rfl⟩

-- In any future heap with a sufficiently advanced release count, even a
-- numerically reused machine address cannot make the old generation readable.
theorem read_retired {id : Nat} (gone : id ≤ h.released) (index : Nat) :
    h.read id index = none := by
  unfold read
  apply if_neg
  intro bad
  unfold generation at bad
  split at bad <;> omega

theorem retired_after_free {t : Heap} {id : Nat}
    (alias : h.borrow = some id) (run : h.free = some t) : id ≤ t.released := by
  by_cases hd : h.dead = true
  · simp [free, hd] at run
  have live : h.dead = false := by simp [hd]
  rw [borrow_live live] at alias
  cases alias
  by_cases hs : h.buf.size = 0
  · rw [free_null live hs] at run
    cases run
    simp [generation, hs]
  · rw [free_live live hs] at run
    cases run
    simp [generation, hs]

theorem stale_after_free {t : Heap} {id : Nat}
    (alias : h.borrow = some id) (run : h.free = some t) (index : Nat) :
    t.read id index = none := read_retired (retired_after_free alias run) index

theorem stale_after_install {t : Heap} {id : Nat} (hc : h.closed)
    (alias : h.borrow = some id)
    (run : (free {h with issued := h.issued + 1, tmp := some b}).bind install = some t)
    (index : Nat) : t.read id index = none := by
  rw [free_then_install hc] at run
  cases run
  rw [borrow_live hc.1] at alias
  cases alias
  apply read_retired
  change h.generation ≤ h.issued
  by_cases hs : h.buf.size = 0
  · simp [generation, hs]
  · simp [generation, hs, hc.live hs]

theorem store_ok {t : Heap} {x : Nat} (good : h.ok) (hx : x ≤ maxWord)
    (run : h.store i x = some t) : t.ok := by
  unfold store at run
  split at run
  · cases run
    exact ⟨good.1, Buf.ok_put good.2 i hx⟩
  · contradiction

-- During a command a temporary may coexist with the owner. The ledger charges
-- one live allocation per non-null slot. A pending allocation is nonempty.
def balanced (s : Heap) : Prop :=
  s.issued = s.released + (if s.buf.size = 0 then 0 else 1) +
    (if s.tmp.isSome then 1 else 0) ∧
  ∀ fresh, s.tmp = some fresh → 0 < fresh.size

theorem closed.balanced (hc : h.closed) : h.balanced := by
  simp [Heap.balanced, hc.2.1, hc.count]

theorem balanced.close (hb : h.balanced) (hd : h.dead = false) (ht : h.tmp = none) :
    h.closed := by
  exact ⟨hd, ht, by simpa [ht] using hb.1⟩

variable {t : Heap}

theorem balanced.alloc {permit : Bool} (hb : h.balanced)
    (run : h.alloc permit n = some t) : t.balanced := by
  unfold Heap.alloc at run
  split at run
  · contradiction
  next clean =>
    have count := hb.1
    simp [clean] at count
    split at run
    next bounds =>
      split at run
      · cases run
        simp [Heap.balanced, count, bounds.1]
      · cases run
        exact hb
    · contradiction

theorem balanced.free (hb : h.balanced) (run : h.free = some t) : t.balanced := by
  unfold Heap.free at run
  split at run
  · contradiction
  split at run
  · cases run
    exact hb
  next hs =>
    cases run
    exact ⟨by simpa [hs] using hb.1, hb.2⟩

theorem balanced.clear (hb : h.balanced) (run : h.clear = some t) : t.balanced := by
  unfold Heap.clear at run
  split at run
  next hs =>
    cases run
    exact ⟨by simpa [hs] using hb.1, hb.2⟩
  · contradiction

theorem balanced.install (hb : h.balanced) (run : h.install = some t) : t.closed := by
  unfold Heap.install at run
  split at run
  · contradiction
  next fresh ht =>
    have pos := hb.2 fresh ht
    split at run
    next hs =>
      cases run
      exact ⟨rfl, rfl, by simpa [hs, ht, Nat.ne_of_gt pos] using hb.1⟩
    · contradiction

theorem balanced.copy (hb : h.balanced) (run : h.copy n = some t) : t.balanced := by
  unfold Heap.copy at run
  split at run
  · contradiction
  next fresh ht =>
    split at run
    · cases run
      simpa [Heap.balanced, ht] using hb
    · contradiction

theorem balanced.store {x : Nat} (hb : h.balanced)
    (run : h.store i x = some t) : t.balanced := by
  unfold Heap.store at run
  split at run
  · cases run
    exact hb
  · contradiction

theorem balanced.freshStore {x : Nat} (hb : h.balanced)
    (run : h.freshStore i x = some t) : t.balanced := by
  unfold Heap.freshStore at run
  split at run
  · contradiction
  next fresh ht =>
    split at run
    · cases run
      simpa [Heap.balanced, ht] using hb
    · contradiction

end Heap
end CL


namespace CL.Heap

-- Only the temporary slot can be discarded. No borrow can name this block.
-- Its provisional issue is transferred to the object's cancellation count,
-- leaving the owner's generation intact. The emitter increments that count
-- only on a successful discard.
def discard (h : Heap) : Option Heap :=
  match h.tmp with
  | none => none
  | some _ =>
    if 0 < h.issued then some {h with issued := h.issued - 1, tmp := none}
    else none

variable {h t : Heap} {n : Nat}

@[simp] theorem discard_empty (ht : h.tmp = none) : h.discard = none := by
  simp [discard, ht]

theorem discard_ready {b : Buf} (ht : h.tmp = some b) (hp : 0 < h.issued) :
    h.discard = some {h with issued := h.issued - 1, tmp := none} := by
  simp [discard, ht, hp]

-- Includes a temporary whose contents have changed since allocation.
theorem discard_pending (ht : h.tmp = none) (b : Buf) :
    discard {h with issued := h.issued + 1, tmp := some b} = some h := by
  cases h with
  | mk issued released buf tmp dead =>
    change tmp = none at ht
    subst tmp
    simp [discard]

theorem discard_after_alloc (hh : h.ok) (hn : 0 < n) (hb : n ≤ maxWord / 8) :
    (h.alloc true n).bind discard = some h := by
  rw [alloc_permitted hh.1.2.1 hn hb]
  exact discard_pending hh.1.2.1 _

theorem discard_preserves (run : h.discard = some t) :
    t.buf = h.buf ∧ t.dead = h.dead ∧ t.released = h.released ∧
    t.issued + 1 = h.issued ∧ t.tmp = none ∧ t.generation = h.generation ∧
    t.borrow = h.borrow ∧ ∀ id i, t.read id i = h.read id i := by
  unfold discard at run
  split at run
  · contradiction
  split at run
  · cases run
    exact ⟨rfl, rfl, rfl, Nat.sub_add_cancel (by omega), rfl, rfl, rfl, fun _ _ => rfl⟩
  · contradiction

theorem discard_once (run : h.discard = some t) :
    t.discard = none ∧ t.install = none ∧ (∀ i, t.freshLoad i = none) ∧
    (∀ i x, t.freshStore i x = none) := by
  have empty := (discard_preserves run).2.2.2.2.1
  simp [discard, install, freshLoad, freshStore, empty]

theorem balanced.discard (hb : h.balanced) (run : h.discard = some t) : t.balanced := by
  unfold Heap.discard at run
  split at run
  · contradiction
  next b pending =>
    split at run
    · cases run
      have ledger := hb.1
      simp only [pending, Option.isSome_some, if_true] at ledger
      simp [Heap.balanced, ledger]
    · contradiction

theorem discard_ok (hb : h.balanced) (hd : h.dead = false) (data : h.buf.ok)
    (run : h.discard = some t) : t.ok := by
  obtain ⟨buf, dead, _, _, empty, _⟩ := discard_preserves run
  exact ⟨(hb.discard run).close (dead.trans hd) empty, buf.symm ▸ data⟩

-- Each counter includes transactions cancelled before transfer of ownership.
-- Slot identity distinguishes independent owners with equal generation numbers.
def pairIssued (left right : Heap) (cancelled : Nat) : Nat :=
  left.issued + right.issued + cancelled

def pairReleased (left right : Heap) (cancelled : Nat) : Nat :=
  left.released + right.released + cancelled

def ownerCount (h : Heap) : Nat := if h.buf.size = 0 then 0 else 1

def temporaryCount (h : Heap) : Nat := if h.tmp.isSome then 1 else 0

variable {left right l' r' : Heap}

theorem pair_balance_pending (hl : left.balanced) (hr : right.balanced) (cancelled : Nat) :
    pairIssued left right cancelled = pairReleased left right cancelled +
      left.ownerCount + right.ownerCount + left.temporaryCount + right.temporaryCount := by
  unfold pairIssued pairReleased ownerCount temporaryCount
  rw [hl.1, hr.1]
  omega

theorem pair_balance (hl : left.closed) (hr : right.closed) (cancelled : Nat) :
    pairIssued left right cancelled =
      pairReleased left right cancelled + left.ownerCount + right.ownerCount := by
  unfold pairIssued pairReleased ownerCount
  rw [hl.count, hr.count]
  omega

-- Nothing is lost from total allocations and exactly one release is paid.
theorem discard_charged (run : h.discard = some t) (other : Heap) (c : Nat) :
    pairIssued t other (c+1) = pairIssued h other c ∧
    pairReleased t other (c+1) = pairReleased h other c + 1 ∧
    pairIssued other t (c+1) = pairIssued other h c ∧
    pairReleased other t (c+1) = pairReleased other h c + 1 := by
  obtain ⟨_, _, released, issued, _⟩ := discard_preserves run
  unfold pairIssued pairReleased
  omega

-- The first request succeeds, the second is denied, and the first block is
-- discarded. Both owners are restored exactly, including any existing borrows.
theorem second_denied {m : Nat} (hl : left.ok) (hr : right.ok)
    (hn : 0 < n) (bn : n ≤ maxWord / 8) (hm : 0 < m) (bm : m ≤ maxWord / 8)
    (c : Nat) :
    ∃ pending, left.alloc true n = some pending ∧ right.alloc false m = some right ∧
      pending.discard = some left ∧ pending.balanced ∧
      pairIssued pending right c = pairIssued left right c + 1 ∧
      pairIssued left right (c+1) = pairIssued pending right c ∧
      pairReleased left right (c+1) = pairReleased left right c + 1 := by
  have take := alloc_permitted hl.1.2.1 hn bn
  have undo := discard_pending hl.1.2.1 (Buf.zero n)
  refine ⟨_, take, alloc_denied hr.1.2.1 hm bm, undo, hl.1.balanced.alloc take,
    ?_, (discard_charged undo right c).1, rfl⟩
  unfold pairIssued
  simp only
  omega

-- Both transfers can commit independently. All earlier owner generations
-- have now been released, while both new buffers remain live.
theorem replaced_pair {a b : Buf} (hl : left.closed) (hr : right.closed)
    (ha : a.ok) (pa : 0 < a.size) (hb : b.ok) (pb : 0 < b.size)
    (runL : (free {left with issued := left.issued + 1, tmp := some a}).bind install = some l')
    (runR : (free {right with issued := right.issued + 1, tmp := some b}).bind install = some r')
    (c : Nat) :
    l'.ok ∧ r'.ok ∧ l'.buf = a ∧ r'.buf = b ∧
    pairIssued l' r' c = pairIssued left right c + 2 ∧
    pairReleased l' r' c = pairIssued left right c := by
  obtain ⟨okL, issuedL, paidL, dataL⟩ := replaced hl ha pa runL
  obtain ⟨okR, issuedR, paidR, dataR⟩ := replaced hr hb pb runR
  refine ⟨okL, okR, dataL, dataR, ?_⟩
  unfold pairIssued pairReleased
  omega

theorem destroyed_pair (hl : left.closed) (hr : right.closed)
    (runL : left.free.bind clear = some l') (runR : right.free.bind clear = some r')
    (c : Nat) :
    l'.ok ∧ r'.ok ∧ l'.buf.size = 0 ∧ r'.buf.size = 0 ∧
    pairIssued l' r' c = pairIssued left right c ∧
    pairReleased l' r' c = pairIssued l' r' c := by
  obtain ⟨okL, issuedL, paidL, emptyL⟩ := destroyed hl runL
  obtain ⟨okR, issuedR, paidR, emptyR⟩ := destroyed hr runR
  refine ⟨okL, okR, emptyL, emptyR, ?_⟩
  unfold pairIssued pairReleased
  omega

end CL.Heap

open CL
namespace Project
structure Obj where
  f_a : CL.Heap
  f_b : CL.Heap
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0⟩
def Obj.valid (o : Obj) : Prop := o.f_a.ok ∧ o.f_b.ok
def Obj.issued (o : Obj) : Nat := o.f_a.issued + o.f_b.issued + o.cancelled
def Obj.released (o : Obj) : Nat := o.f_a.released + o.f_b.released + o.cancelled
abbrev Permit := Nat → Bool
def Obj.live (o : Obj) : Nat := o.f_a.ownerCount + o.f_b.ownerCount
def Drained (o : Obj) : Prop := o.f_a.buf.size = 0 ∧ o.f_b.buf.size = 0 ∧ o.issued = o.released
namespace F_replace
structure Args where
  p_s : Obj
  p_x : Nat
def allowed (a : Args) : Prop := a.p_x ≤ maxWord
def sample : Args := ⟨Obj.empty, 0⟩
end F_replace

namespace F_drop
structure Args where
  p_s : Obj
def allowed (_a : Args) : Prop := True
def sample : Args := ⟨Obj.empty⟩
end F_drop

-- This probe also accepts asymmetric input (only one owner live).
def invariant (_ : Obj) : Prop := True
theorem initial : invariant Obj.empty := trivial

namespace F_replace

def cancelled (a : Args) : Args :=
  {a with p_s := {a.p_s with cancelled := a.p_s.cancelled + 1}}

def fresh (h : Heap) (x : Nat) : Heap :=
  ⟨h.issued+1, h.issued, (Buf.zero 1).put 0 x, none, false⟩

def replaced (a : Args) : Args :=
  ⟨⟨fresh a.p_s.f_a a.p_x, fresh a.p_s.f_b a.p_x, a.p_s.cancelled⟩, a.p_x⟩

def post (a t : Args) (permit : Permit) (r : Bool) : Prop :=
  if permit 0 then
    if permit 1 then
      r = true ∧ t = replaced a ∧
      t.p_s.f_a.buf.data 0 = a.p_x ∧ t.p_s.f_b.buf.data 0 = a.p_x ∧
      t.p_s.issued = a.p_s.issued + 2 ∧ t.p_s.released = a.p_s.issued
    else
      r = false ∧ t = cancelled a ∧
      t.p_s.issued = a.p_s.issued + 1 ∧ t.p_s.released = a.p_s.released + 1
  else r = false ∧ t = a

end F_replace

namespace F_drop

def cleared (h : Heap) : Heap := ⟨h.issued, h.issued, Buf.zero 0, none, false⟩

def dropped (a : Args) : Args :=
  ⟨⟨cleared a.p_s.f_a, cleared a.p_s.f_b, a.p_s.cancelled⟩⟩

def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t = dropped a ∧ t.p_s.issued = a.p_s.issued ∧ t.p_s.released = a.p_s.issued

end F_drop

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1⟩ := h.1
  have b0 := f0.1.count
  have b1 := f1.1.count
  unfold Obj.issued Obj.released Obj.live Heap.ownerCount
  omega
namespace F_replace
def valid (a : Args) : Prop := Good a.p_s ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Permit
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, false, false⟩
def body : CL.Cmd State Bool :=
  (CL.seq (fun _ (s : State) => (((CL.lit (1 : Nat)) s).bind (fun n => s.a.p_s.f_a.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_s.f_a.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.lit (1 : Nat)) s).bind (fun n => s.a.p_s.f_b.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_s.f_b.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_s.f_a.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_s := {s.a.p_s with cancelled := s.a.p_s.cancelled + 1, f_a := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.lit (0 : Nat)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_x)) s).bind (fun x => s.a.p_s.f_a.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (((CL.lit (0 : Nat)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_x)) s).bind (fun x => s.a.p_s.f_b.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_a.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_b.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_s.f_a.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_s.f_b.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))))))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_s ∧ post a t.a permit r)
end F_replace

namespace F_drop
def valid (a : Args) : Prop := Good a.p_s ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Permit
def init (a : Args) (permit : Permit) : State := ⟨a, permit⟩
def body : CL.Cmd State Bool :=
  (CL.seq (fun _ (s : State) => (s.a.p_s.f_a.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_a.clear).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_a := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_b.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_b.clear).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_b := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_s ∧ post a t.a permit r ∧ Drained t.a.p_s)
end F_drop

namespace F_replace

theorem proved : Claim := by
  intro a permit hv
  obtain ⟨ha, hb⟩ := hv.1.1
  have x : a.p_x ≤ maxWord := hv.2
  have size : 1 ≤ maxWord / 8 := by decide
  cases p : permit 0 with
  | false =>
    refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, Heap.alloc, ha.1.2.1, p, size]
    · simp [post, init, p]
  | true =>
    cases q : permit 1 with
    | false =>
      refine ⟨0, ⟨cancelled a, permit, true, false⟩, false, ?_, ⟨⟨ha, hb⟩, trivial⟩, ?_⟩
      · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, Heap.alloc,
              ha.1.2.1, hb.1.2.1, p, q, size, Heap.discard_pending ha.1.2.1, cancelled]
      · simp [post, p, q, cancelled, Obj.issued, Obj.released, Nat.add_assoc]
    | true =>
      have data := Buf.ok_put (Buf.zero_ok size) 0 x
      refine ⟨0, ⟨replaced a, permit, true, true⟩, true, ?_, ?_, ?_⟩
      · cases left : a.p_s.f_a.buf.size <;> cases right : a.p_s.f_b.buf.size <;>
          simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, CL.get,
                Heap.alloc, Heap.freshStore, Heap.free, Heap.install, ha.1.1, hb.1.1,
                ha.1.2.1, hb.1.2.1, size, p, q, replaced, fresh,
                ha.1.count, hb.1.count, left, right]
      · exact ⟨⟨Heap.installed_ok _ data (Nat.zero_lt_succ 0),
                 Heap.installed_ok _ data (Nat.zero_lt_succ 0)⟩, trivial⟩
      · simp [post, p, q, replaced, fresh, Obj.issued, Obj.released]
        omega
end F_replace

namespace F_drop

theorem proved : Claim := by
  intro a permit hv
  obtain ⟨ha, hb⟩ := hv.1.1
  refine ⟨0, init (dropped a) permit, true, ?_, ?_, ?_, ?_⟩
  · cases left : a.p_s.f_a.buf.size <;> cases right : a.p_s.f_b.buf.size <;>
      simp [body, init, CL.seq, CL.lit, CL.ret, Heap.free, Heap.clear, ha.1.1, hb.1.1,
            ha.1.2.1, hb.1.2.1, dropped, cleared, ha.1.count, hb.1.count, left, right]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

end F_drop

theorem checked_replace : F_replace.Claim := F_replace.proved
theorem possible_replace : ∃ a : F_replace.Args, F_replace.valid a := F_replace.witness
#print axioms checked_replace
#print axioms possible_replace
theorem checked_drop : F_drop.Claim := F_drop.proved
theorem possible_drop : ∃ a : F_drop.Args, F_drop.valid a := F_drop.witness
#print axioms checked_drop
#print axioms possible_drop
inductive Request where
  | q_replace (a : F_replace.Args) (p : Permit) (h : F_replace.allowed a)
  | q_drop (a : F_drop.Args) (p : Permit) (h : F_drop.allowed a)
inductive Executes : Obj → Request → Obj → Prop where
  | do_replace (s : Obj) (a : F_replace.Args) (p : Permit) (h : F_replace.allowed a) (fuel : Nat) (t : F_replace.State) (r : Bool)
      (run : F_replace.body fuel (F_replace.init {a with p_s := s} p) = some (t, some r))
      (spec : F_replace.post {a with p_s := s} t.a p r) :
      Executes s (.q_replace a p h) t.a.p_s
  | do_drop (s : Obj) (a : F_drop.Args) (p : Permit) (h : F_drop.allowed a) (fuel : Nat) (t : F_drop.State) (r : Bool)
      (run : F_drop.body fuel (F_drop.init {a with p_s := s} p) = some (t, some r))
      (spec : F_drop.post {a with p_s := s} t.a p r) :
      Executes s (.q_drop a p h) t.a.p_s
theorem execute (s : Obj) (hs : Good s) (q : Request) :
    ∃ t, Executes s q t ∧ Good t := by
  cases q with
  | q_replace a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_replace {a with p_s := s} p ⟨hs, h⟩
    exact ⟨_, .do_replace s a p h f t r run spec, ok⟩
  | q_drop a p h =>
    obtain ⟨f, t, r, run, ok, spec, _⟩ := checked_drop {a with p_s := s} p ⟨hs, h⟩
    exact ⟨_, .do_drop s a p h f t r run spec, ok⟩
inductive Trace : Obj → List Request → Obj → Prop where
  | nil (s : Obj) : Trace s [] s
  | cons {s t u : Obj} {q : Request} {qs : List Request}
      (step : Executes s q t) (safe : Good t) (tail : Trace t qs u) :
      Trace s (q :: qs) u

theorem run_trace (qs : List Request) (s : Obj) (hs : Good s) :
    ∃ t, Trace s qs t ∧ Good t := by
  induction qs generalizing s with
  | nil => exact ⟨_, .nil s, hs⟩
  | cons q qs ih =>
    obtain ⟨t, step, ok⟩ := execute s hs q
    obtain ⟨u, steps, final⟩ := ih t ok
    exact ⟨u, .cons step ok steps, final⟩
theorem lifetime (qs : List Request) :
    ∃ t fuel u r, Trace Obj.empty qs t ∧ Good t ∧
      F_drop.body fuel (F_drop.init ⟨t⟩ (fun _ => true)) = some (u, some r) ∧
      Good u.a.p_s ∧ F_drop.post ⟨t⟩ u.a (fun _ => true) r ∧ Drained u.a.p_s := by
  obtain ⟨t, trace, ok⟩ := run_trace qs Obj.empty good_empty
  obtain ⟨fuel, u, r, run, h⟩ := checked_drop ⟨t⟩ (fun _ => true) ⟨ok, trivial⟩
  exact ⟨t, fuel, u, r, trace, ok, run, h⟩
#print axioms lifetime
#print axioms accounted
end Project
