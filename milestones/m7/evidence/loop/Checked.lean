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

open CL
namespace Project
structure Obj where
  f_bins : CL.Heap
  f_width : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0⟩
def Obj.valid (o : Obj) : Prop := o.f_bins.ok ∧ o.f_width ≤ maxWord
def Drained (o : Obj) : Prop := o.f_bins.buf.size = 0 ∧ o.f_bins.issued = o.f_bins.released
namespace F_bump
structure Args where
  p_c : Obj
  p_i : Nat
def allowed (a : Args) : Prop := a.p_i ≤ maxWord
def sample : Args := ⟨Obj.empty, 0⟩
end F_bump

namespace F_lookup
structure Args where
  p_c : Obj
  p_i : Nat
def allowed (a : Args) : Prop := a.p_i ≤ maxWord
def sample : Args := ⟨Obj.empty, 0⟩
end F_lookup

namespace F_destroy
structure Args where
  p_c : Obj
def allowed (_a : Args) : Prop := True
def sample : Args := ⟨Obj.empty⟩
end F_destroy

-- Every allocated word is a counter. Absent indices have count zero.
def invariant (c : Obj) : Prop := c.f_width = c.f_bins.buf.size
theorem initial : invariant Obj.empty := rfl

def count (c : Obj) (j : Nat) : Nat :=
  if j < c.f_width then c.f_bins.buf.data j else 0

namespace F_bump

def incremented (a t : Args) : Prop :=
  t.p_i = a.p_i ∧
  ∀ j, count t.p_c j = count a.p_c j + (if j = a.p_i then 1 else 0)

-- Existing indices never allocate. Growth uses exactly one new generation,
-- retires the old generation if present, and leaves intervening counts zero.
def post (a t : Args) (permit r : Bool) : Prop :=
  if a.p_i < a.p_c.f_width then
    if count a.p_c a.p_i = maxWord then r = false ∧ t = a
    else r = true ∧ t.p_c.f_width = a.p_c.f_width ∧
      t.p_c.f_bins.issued = a.p_c.f_bins.issued ∧
      t.p_c.f_bins.released = a.p_c.f_bins.released ∧ incremented a t
  else if a.p_i ≥ maxWord / 8 then r = false ∧ t = a
  else if permit then r = true ∧ t.p_c.f_width = a.p_i + 1 ∧
    t.p_c.f_bins.issued = a.p_c.f_bins.issued + 1 ∧
    t.p_c.f_bins.released = a.p_c.f_bins.issued ∧ incremented a t
  else r = false ∧ t = a

end F_bump

namespace F_lookup

def post (a t : Args) (_ : Bool) (r : Nat) : Prop := t = a ∧ r = count a.p_c a.p_i

end F_lookup

namespace F_destroy

def post (a t : Args) (_ : Bool) (r : Bool) : Prop :=
  r = true ∧ t.p_c.f_width = 0 ∧ t.p_c.f_bins.issued = a.p_c.f_bins.issued ∧
    (∀ j, count t.p_c j = 0)

end F_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
namespace F_bump
def valid (a : Args) : Prop := Good a.p_c ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
  v_j : Nat
  v_p : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit, 0, false⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_c.f_width)))
def step1 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_j)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_c.f_bins.load i)) s).bind (fun x => s.a.p_c.f_bins.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.lt (CL.get (fun s : State => s.a.p_i)) (CL.get (fun s : State => s.a.p_c.f_width))) (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.a.p_i)) s).bind (fun i => s.a.p_c.f_bins.load i)) (CL.lit (18446744073709551615 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.a.p_i)) s).bind (fun i => ((CL.add (fun (s : State) => ((CL.get (fun s : State => s.a.p_i)) s).bind (fun i => s.a.p_c.f_bins.load i)) (CL.lit (1 : Nat))) s).bind (fun x => s.a.p_c.f_bins.store i x))).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.ret (CL.lit (true : Bool))))) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_i)) (CL.lit (2305843009213693951 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.add (CL.get (fun s : State => s.a.p_i)) (CL.lit (1 : Nat))) s).bind (fun n => s.a.p_c.f_bins.alloc s.permit n)).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_c.f_bins.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.a.p_i)) s).bind (fun i => ((CL.lit (1 : Nat)) s).bind (fun x => s.a.p_c.f_bins.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_c.f_bins.free).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_c.f_bins.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_c := {s.a.p_c with f_width := x}}}) (CL.add (CL.get (fun s : State => s.a.p_i)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool)))))))))))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_c ∧ post a t.a permit r)
end F_bump

namespace F_lookup
def valid (a : Args) : Prop := Good a.p_c ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit⟩
def body : CL.Cmd State Nat :=
  (CL.seq (CL.branch (CL.lt (CL.get (fun s : State => s.a.p_i)) (CL.get (fun s : State => s.a.p_c.f_width))) (CL.ret (fun (s : State) => ((CL.get (fun s : State => s.a.p_i)) s).bind (fun i => s.a.p_c.f_bins.load i))) CL.skip)
    (CL.ret (CL.lit (0 : Nat))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_c ∧ post a t.a permit r)
end F_lookup

namespace F_destroy
def valid (a : Args) : Prop := Good a.p_c ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit⟩
def body : CL.Cmd State Bool :=
  (CL.seq (fun _ (s : State) => (s.a.p_c.f_bins.free).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_c.f_bins.clear).bind (fun k => some ({s with a := {s.a with p_c := {s.a.p_c with f_bins := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_c := {s.a.p_c with f_width := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_c ∧ post a t.a permit r ∧ Drained t.a.p_c)
end F_destroy

namespace F_bump

-- The fresh allocation has the old prefix through j and zeros thereafter.
private def phase (a : Args) (j : Nat) : State :=
  let h := a.p_c.f_bins
  let b := (Buf.zero (a.p_i+1)).copyPrefix h.buf j
  let k := {h with issued := h.issued + 1, tmp := some b}
  ⟨{a with p_c := {a.p_c with f_bins := k}}, true, j, false⟩

private theorem extend (dst src : Buf) (j : Nat) :
    (dst.copyPrefix src j).put j (src.data j) = dst.copyPrefix src (j+1) := by
  simp only [Buf.put, Buf.copyPrefix, Buf.mk.injEq, true_and]
  funext i
  split <;> split <;> simp_all <;> omega

private theorem runCopy (a : Args) (hv : valid a) (space : a.p_c.f_width ≤ a.p_i)
    (f j : Nat) (small : j ≤ a.p_c.f_width) (enough : a.p_c.f_width - j ≤ f) :
    CL.loop cond1 step1 (f+1) (phase a j) = some (phase a a.p_c.f_width, none) := by
  have guard (k : Nat) : cond1 (phase a k) = some (decide (k < a.p_c.f_width)) := by
    simp [cond1, phase, CL.lt, CL.get]
  induction f generalizing j with
  | zero =>
    have eq : j = a.p_c.f_width := by omega
    subst j
    simp [CL.loop, guard]
  | succ f ih =>
    by_cases active : j < a.p_c.f_width
    · have width : a.p_c.f_width = a.p_c.f_bins.buf.size := hv.1.2
      have bounded : a.p_c.f_width ≤ maxWord := hv.1.1.2
      have clean := hv.1.1.1.1.1
      have src : j < a.p_c.f_bins.buf.size := by omega
      have dst : j < a.p_i + 1 := by omega
      have fits : j + 1 ≤ maxWord := by omega
      have step : step1 (f+1) (phase a j) = some (phase a (j+1), none) := by
        simp [phase, step1, CL.seq, CL.assign, CL.get, CL.lit, CL.add, Heap.load,
              Heap.freshStore, src, dst, clean, fits, extend]
      rw [CL.loop]
      simp only [guard, active, decide_true, Option.bind_some, step,
                 if_true, bind, Option.bind, pure]
      exact ih (j+1) active (by omega)
    · have eq : j = a.p_c.f_width := by omega
      subst j
      rw [CL.loop]
      simp [guard]

end F_bump

namespace F_bump

-- The old prefix is copied into zero-filled storage before setting the new bin.
def expanded (a : Args) : Buf :=
  ((Buf.zero (a.p_i + 1)).copyPrefix a.p_c.f_bins.buf a.p_c.f_width).put a.p_i 1

theorem expanded_ok (a : Args) (ok : Good a.p_c) (fits : a.p_i + 1 ≤ maxWord / 8) :
    (expanded a).ok := by
  have same : a.p_c.f_width = a.p_c.f_bins.buf.size := ok.2
  have src : a.p_c.f_width ≤ a.p_c.f_bins.buf.size := by omega
  exact Buf.ok_put (Buf.copyPrefix_ok (Buf.zero_ok fits) ok.1.1.2 src) _ (by decide)

theorem expanded_count (a : Args) (outside : ¬ a.p_i < a.p_c.f_width)
    (h : Heap) (buf : h.buf = expanded a) :
    incremented a ⟨⟨h, a.p_i + 1⟩, a.p_i⟩ := by
  refine ⟨rfl, fun j => ?_⟩
  by_cases target : j = a.p_i
  · subst j
    simp [count, buf, expanded, outside]
  by_cases present : j < a.p_i + 1
  · simp [count, buf, expanded, target, present, Buf.put_other _ _ _ _ target]
  · have absent : ¬ j < a.p_c.f_width := by omega
    simp [count, target, present, absent]

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_c.f_bins.ok := hv.1.1.1
  have size : a.p_c.f_width = a.p_c.f_bins.buf.size := hv.1.2
  by_cases inside : a.p_i < a.p_c.f_width
  · have index : a.p_i < a.p_c.f_bins.buf.size := by omega
    have read := Heap.load_live h.1.1 index
    by_cases full : a.p_c.f_bins.buf.data a.p_i = 18446744073709551615
    · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
      · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.eq, CL.lit, CL.ret,
          inside, read, full]
      · simp [post, init, count, inside, full, maxWord]
    have bound := h.2.2 a.p_i index
    have fits : a.p_c.f_bins.buf.data a.p_i + 1 ≤ maxWord := by
      unfold maxWord at *
      omega
    let b := a.p_c.f_bins.buf.put a.p_i (a.p_c.f_bins.buf.data a.p_i + 1)
    let k := {a.p_c.f_bins with buf := b}
    refine ⟨0, ⟨⟨⟨k, a.p_c.f_width⟩, a.p_i⟩, permit, 0, false⟩, true, ?_, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.eq, CL.lit, CL.ret,
        CL.skip, CL.add, inside, read, full, fits, Heap.store_live h.1.1 index, k, b]
    · exact ⟨⟨Heap.store_ok h fits (Heap.store_live h.1.1 index _), hv.1.1.2⟩, size⟩
    · rw [post, if_pos inside, if_neg (by simpa [count, inside, maxWord] using full)]
      refine ⟨rfl,rfl,rfl,rfl,rfl,fun j => ?_⟩
      by_cases target : j = a.p_i
      · subst j
        simp [count, k, b, inside]
      · simp [count, k, b, target, Buf.put_other _ _ _ _ target]
  by_cases huge : a.p_i ≥ 2305843009213693951
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
        CL.skip, inside, huge]
    · simp [post, init, inside, maxWord, huge]
  have words : a.p_i + 1 ≤ maxWord / 8 := by unfold maxWord; omega
  have fits : a.p_i + 1 ≤ maxWord := by unfold maxWord; omega
  have amount : a.p_c.f_width ≤ a.p_i + 1 := by omega
  cases permit with
  | false =>
    refine ⟨0, init a false, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
        CL.skip, CL.add, inside, huge, fits, Heap.alloc, h.1.2.1, words]
    · simp [post, init, inside, maxWord, huge]
  | true =>
    let k : Heap := ⟨a.p_c.f_bins.issued+1, a.p_c.f_bins.issued, expanded a, none, false⟩
    refine ⟨a.p_c.f_width+1, ⟨⟨⟨k,a.p_i+1⟩,a.p_i⟩, true, a.p_c.f_width, true⟩, true, ?_, ?_, ?_⟩
    · have cp := runCopy a hv (Nat.le_of_not_gt inside) a.p_c.f_width 0 (Nat.zero_le _) (by omega)
      have zero (dst src : Buf) : dst.copyPrefix src 0 = dst := by simp [Buf.copyPrefix]
      simp only [phase, zero] at cp
      have src : a.p_c.f_width ≤ a.p_c.f_bins.buf.size := by omega
      by_cases empty : a.p_c.f_bins.buf.size = 0
      · have old : a.p_c.f_width = 0 := size.trans empty
        simp [old, h.1.empty empty, h.1.1] at cp
        simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
          CL.skip, CL.add, CL.assign, inside, huge, fits, words, h.1.1, h.1.2.1,
          cp, Heap.alloc, Heap.freshStore, Heap.free, Heap.install,
          empty, old, h.1.empty empty, k, expanded]
      · simp [h.1.live empty, h.1.1] at cp
        simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
          CL.skip, CL.add, CL.assign, inside, huge, fits, words, h.1.1, h.1.2.1,
          cp, Heap.alloc, Heap.freshStore, Heap.free, Heap.install,
          empty, src, amount, h.1.live empty, k, expanded]
    · exact ⟨⟨Heap.installed_ok _ (expanded_ok a hv.1 words) (Nat.zero_lt_succ _), fits⟩, rfl⟩
    · have small : ¬ a.p_i ≥ maxWord / 8 := huge
      rw [post, if_neg inside, if_neg small, if_pos rfl]
      exact ⟨rfl,rfl,rfl,rfl,expanded_count a inside k rfl⟩

end F_bump

namespace F_lookup

theorem proved : Claim := by
  intro a permit hv
  have size : a.p_c.f_width = a.p_c.f_bins.buf.size := hv.1.2
  refine ⟨0, init a permit, count a.p_c a.p_i, ?_, hv.1, rfl, rfl⟩
  by_cases inside : a.p_i < a.p_c.f_width
  · have index : a.p_i < a.p_c.f_bins.buf.size := by omega
    simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ret, count,
      inside, Heap.load_live hv.1.1.1.1.1 index]
  · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ret, CL.skip, CL.lit,
      count, inside]

end F_lookup

namespace F_destroy

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_c.f_bins.ok := hv.1.1.1
  let k : Heap := ⟨a.p_c.f_bins.issued,a.p_c.f_bins.issued,Buf.zero 0,none,false⟩
  refine ⟨0, ⟨⟨⟨k,0⟩⟩,permit⟩, true, ?_, ⟨⟨Heap.empty_ok _,Nat.zero_le _⟩,rfl⟩,
    ⟨rfl,rfl,rfl,?_⟩,rfl,rfl⟩
  · by_cases empty : a.p_c.f_bins.buf.size = 0
    · simp [body, init, CL.seq, CL.assign, CL.lit, CL.ret, Heap.free, Heap.clear,
        h.1.1, h.1.2.1, empty, k, h.1.empty empty]
    · simp [body, init, CL.seq, CL.assign, CL.lit, CL.ret, Heap.free, Heap.clear,
        h.1.1, h.1.2.1, empty, k, h.1.live empty]
  · simp [count]

end F_destroy

theorem checked_bump : F_bump.Claim := F_bump.proved
theorem possible_bump : ∃ a : F_bump.Args, F_bump.valid a := F_bump.witness
#print axioms checked_bump
#print axioms possible_bump
theorem checked_lookup : F_lookup.Claim := F_lookup.proved
theorem possible_lookup : ∃ a : F_lookup.Args, F_lookup.valid a := F_lookup.witness
#print axioms checked_lookup
#print axioms possible_lookup
theorem checked_destroy : F_destroy.Claim := F_destroy.proved
theorem possible_destroy : ∃ a : F_destroy.Args, F_destroy.valid a := F_destroy.witness
#print axioms checked_destroy
#print axioms possible_destroy
inductive Request where
  | q_bump (a : F_bump.Args) (p : Bool) (h : F_bump.allowed a)
  | q_lookup (a : F_lookup.Args) (p : Bool) (h : F_lookup.allowed a)
  | q_destroy (a : F_destroy.Args) (p : Bool) (h : F_destroy.allowed a)
inductive Executes : Obj → Request → Obj → Prop where
  | do_bump (s : Obj) (a : F_bump.Args) (p : Bool) (h : F_bump.allowed a) (fuel : Nat) (t : F_bump.State) (r : Bool)
      (run : F_bump.body fuel (F_bump.init {a with p_c := s} p) = some (t, some r))
      (spec : F_bump.post {a with p_c := s} t.a p r) :
      Executes s (.q_bump a p h) t.a.p_c
  | do_lookup (s : Obj) (a : F_lookup.Args) (p : Bool) (h : F_lookup.allowed a) (fuel : Nat) (t : F_lookup.State) (r : Nat)
      (run : F_lookup.body fuel (F_lookup.init {a with p_c := s} p) = some (t, some r))
      (spec : F_lookup.post {a with p_c := s} t.a p r) :
      Executes s (.q_lookup a p h) t.a.p_c
  | do_destroy (s : Obj) (a : F_destroy.Args) (p : Bool) (h : F_destroy.allowed a) (fuel : Nat) (t : F_destroy.State) (r : Bool)
      (run : F_destroy.body fuel (F_destroy.init {a with p_c := s} p) = some (t, some r))
      (spec : F_destroy.post {a with p_c := s} t.a p r) :
      Executes s (.q_destroy a p h) t.a.p_c
theorem execute (s : Obj) (hs : Good s) (q : Request) :
    ∃ t, Executes s q t ∧ Good t := by
  cases q with
  | q_bump a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_bump {a with p_c := s} p ⟨hs, h⟩
    exact ⟨_, .do_bump s a p h f t r run spec, ok⟩
  | q_lookup a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_lookup {a with p_c := s} p ⟨hs, h⟩
    exact ⟨_, .do_lookup s a p h f t r run spec, ok⟩
  | q_destroy a p h =>
    obtain ⟨f, t, r, run, ok, spec, _⟩ := checked_destroy {a with p_c := s} p ⟨hs, h⟩
    exact ⟨_, .do_destroy s a p h f t r run spec, ok⟩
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
      F_destroy.body fuel (F_destroy.init ⟨t⟩ true) = some (u, some r) ∧
      Good u.a.p_c ∧ F_destroy.post ⟨t⟩ u.a true r ∧ Drained u.a.p_c := by
  obtain ⟨t, trace, ok⟩ := run_trace qs Obj.empty good_empty
  obtain ⟨fuel, u, r, run, h⟩ := checked_destroy ⟨t⟩ true ⟨ok, trivial⟩
  exact ⟨t, fuel, u, r, trace, ok, run, h⟩
#print axioms lifetime
end Project
