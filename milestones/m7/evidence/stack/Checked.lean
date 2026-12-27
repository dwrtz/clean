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
  f_data : CL.Heap
  f_len : Nat
  f_cap : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_data.ok ∧ o.f_len ≤ maxWord ∧ o.f_cap ≤ maxWord
def Drained (o : Obj) : Prop := o.f_data.buf.size = 0 ∧ o.f_data.issued = o.f_data.released
namespace F_push
structure Args where
  p_s : Obj
  p_x : Nat
def allowed (a : Args) : Prop := a.p_x ≤ maxWord
def sample : Args := ⟨Obj.empty, 0⟩
end F_push

namespace F_pop
structure Args where
  p_s : Obj
  p_out : CL.Buf
def allowed (a : Args) : Prop := (a.p_out.ok ∧ 0 < a.p_out.size)
def sample : Args := ⟨Obj.empty, Buf.zero 1⟩
end F_pop

namespace F_destroy
structure Args where
  p_s : Obj
def allowed (_a : Args) : Prop := True
def sample : Args := ⟨Obj.empty⟩
end F_destroy

-- The physical allocation has exactly cap words. Only the prefix through
-- len-1 is part of the stack, in order from bottom to top.
def invariant (s : Obj) : Prop :=
  s.f_len ≤ s.f_cap ∧ s.f_data.buf.size = s.f_cap

theorem initial : invariant Obj.empty := ⟨Nat.le_refl _, rfl⟩

def contents (s : Obj) : List Nat := (List.range s.f_len).map s.f_data.buf.data

namespace F_push

def growth (cap : Nat) : Nat := if cap = 0 then 4 else cap * 2

def inPlace (a : Args) : Args :=
  let s := a.p_s
  let b := s.f_data.buf.put s.f_len a.p_x
  ⟨⟨{s.f_data with buf := b}, s.f_len + 1, s.f_cap⟩, a.p_x⟩

def grown (a : Args) : Args :=
  let s := a.p_s
  let k := growth s.f_cap
  let b := ((Buf.zero k).copyPrefix s.f_data.buf s.f_len).put s.f_len a.p_x
  let heap : Heap := ⟨s.f_data.issued + 1, s.f_data.issued, b, none, false⟩
  ⟨⟨heap, s.f_len + 1, k⟩, a.p_x⟩

-- A successful push appends exactly one word. A failed push leaves the
-- entire state, including backing storage and allocation counters, untouched.
def post (a t : Args) (permit r : Bool) : Prop :=
  if a.p_s.f_len = a.p_s.f_cap then
    if a.p_s.f_cap > 1152921504606846975 ∨ permit = false then r = false ∧ t = a
    else r = true ∧ t = grown a ∧ contents t.p_s = contents a.p_s ++ [a.p_x]
  else r = true ∧ t = inPlace a ∧ contents t.p_s = contents a.p_s ++ [a.p_x]

end F_push

namespace F_pop

def popped (a : Args) : Args :=
  let last := a.p_s.f_len - 1
  ⟨{a.p_s with f_len := last}, a.p_out.put 0 (a.p_s.f_data.buf.data last)⟩

def post (a t : Args) (_permit r : Bool) : Prop :=
  if a.p_s.f_len = 0 then r = false ∧ t = a
  else r = true ∧ t = popped a ∧ contents a.p_s = contents t.p_s ++ [t.p_out.data 0]

end F_pop

namespace F_destroy

def drained (a : Args) : Args :=
  let e := a.p_s.f_data.issued
  ⟨⟨⟨e, e, Buf.zero 0, none, false⟩, 0, 0⟩⟩

def post (a t : Args) (_permit r : Bool) : Prop := r = true ∧ t = drained a

end F_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
namespace F_push
def valid (a : Args) : Prop := Good a.p_s ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
  v_k : Nat
  v_p : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit, 0, false⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_s.f_len)) (CL.get (fun s : State => s.a.p_s.f_cap))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_s.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_k := x}) (CL.lit (4 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_s.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_k := x}) (CL.mul (CL.get (fun s : State => s.a.p_s.f_cap)) (CL.lit (2 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_k)) s).bind (fun n => s.a.p_s.f_data.alloc s.permit n)).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_s.f_data.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.a.p_s.f_len)) s).bind (fun n => s.a.p_s.f_data.copy n)).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_data.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_s.f_data.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_cap := x}}}) (CL.get (fun s : State => s.v_k))))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.a.p_s.f_len)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_x)) s).bind (fun x => s.a.p_s.f_data.store i x))).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_len := x}}}) (CL.add (CL.get (fun s : State => s.a.p_s.f_len)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_s ∧ post a t.a permit r)
end F_push

namespace F_pop
def valid (a : Args) : Prop := Good a.p_s ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_s.f_len)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_len := x}}}) (CL.sub (CL.get (fun s : State => s.a.p_s.f_len)) (CL.lit (1 : Nat))))
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.a.p_s.f_len)) s).bind (fun i => s.a.p_s.f_data.load i)))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_s ∧ post a t.a permit r)
end F_pop

namespace F_destroy
def valid (a : Args) : Prop := Good a.p_s ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Bool
def init (a : Args) (permit : Bool) : State := ⟨a, permit⟩
def body : CL.Cmd State Bool :=
  (CL.seq (fun _ (s : State) => (s.a.p_s.f_data.free).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_s.f_data.clear).bind (fun k => some ({s with a := {s.a with p_s := {s.a.p_s with f_data := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_len := x}}}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_cap := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))
def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_s ∧ post a t.a permit r ∧ Drained t.a.p_s)
end F_destroy

namespace F_push

theorem appended (s t : Obj) (x : Nat) (len : t.f_len = s.f_len + 1)
    (old : ∀ i, i < s.f_len → t.f_data.buf.data i = s.f_data.buf.data i)
    (top : t.f_data.buf.data s.f_len = x) :
    contents t = contents s ++ [x] := by
  unfold contents
  rw [len, List.range_succ, List.map_append, List.map_singleton, top]
  exact congrArg (fun xs => xs ++ [x]) (List.map_congr_left fun i hi =>
    old i (List.mem_range.mp hi))

theorem kept_inPlace (a : Args) :
    contents (inPlace a).p_s = contents a.p_s ++ [a.p_x] := by
  apply appended _ _ _ rfl
  · intro i hi
    exact Buf.put_other _ _ _ _ (Nat.ne_of_lt hi)
  · exact Buf.put_same _ _ _

theorem kept_grown (a : Args) :
    contents (grown a).p_s = contents a.p_s ++ [a.p_x] := by
  apply appended _ _ _ rfl
  · intro i hi
    simp [grown, Nat.ne_of_lt hi, hi]
  · exact Buf.put_same _ _ _

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  have hx : a.p_x ≤ maxWord := hv.2
  have cap : a.p_s.f_cap ≤ maxWord := hv.1.1.2.2
  have ⟨len, size⟩ := hv.1.2
  by_cases full : a.p_s.f_len = a.p_s.f_cap
  case neg =>
    have slot : a.p_s.f_len < a.p_s.f_data.buf.size := by omega
    have inc : a.p_s.f_len + 1 ≤ maxWord := by omega
    refine ⟨0, init (inPlace a) permit, true, ?_, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.skip, CL.assign, CL.add,
            CL.lit, CL.ret, Heap.store, inPlace, full, h.1.1, slot, inc]
    · exact ⟨⟨⟨h.1, Buf.ok_put h.2 _ hx⟩, inc, cap⟩, by
        simp only [init, inPlace, invariant, Buf.put_size]
        omega⟩
    · rw [post, if_neg full]
      exact ⟨rfl, rfl, kept_inPlace a⟩
  by_cases huge : a.p_s.f_cap > 1152921504606846975
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.get, CL.lit, CL.ret, full, huge]
    · rw [post, if_pos full, if_pos (Or.inl huge)]
      exact ⟨rfl, rfl⟩
  have dbl : a.p_s.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have larger : a.p_s.f_cap < growth a.p_s.f_cap := by unfold growth; split <;> omega
  have bytes : growth a.p_s.f_cap ≤ maxWord / 8 := by
    unfold growth maxWord
    split <;> omega
  have positive : 0 < growth a.p_s.f_cap := by omega
  have max : growth a.p_s.f_cap ≤ maxWord := by omega
  have inc : a.p_s.f_cap + 1 ≤ maxWord := by omega
  cases permit with
  | false =>
    have same : (⟨⟨a.p_s.f_data, a.p_s.f_len, a.p_s.f_cap⟩, a.p_x⟩ : Args) = a := rfl
    refine ⟨0, ⟨a, false, growth a.p_s.f_cap, false⟩, false, ?_, hv.1, ?_⟩
    · by_cases z : a.p_s.f_cap = 0
      · simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, Heap.alloc, growth, full, z, h.1.2.1, maxWord]
        simpa only [full, z] using same
      · simp [growth, z] at bytes positive
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.mul, Heap.alloc, growth, full, huge, z, h.1.2.1, dbl, bytes, positive]
        simpa only [full] using same
    · rw [post, if_pos full, if_pos (Or.inr rfl)]
      exact ⟨rfl, rfl⟩
  | true =>
    refine ⟨0, ⟨grown a, true, growth a.p_s.f_cap, true⟩, true, ?_, ?_, ?_⟩
    · by_cases z : a.p_s.f_cap = 0
      · have null : a.p_s.f_data.buf.size = 0 := by omega
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.add, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
             grown, growth, full, z, h.1.1, h.1.2.1, null, h.1.empty null, maxWord]
      · have live : a.p_s.f_data.buf.size ≠ 0 := by omega
        have room := Nat.le_of_lt larger
        simp [growth, z] at bytes positive larger room
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.mul, CL.add, Heap.alloc, Heap.copy, Heap.free, Heap.install,
             Heap.store, grown, growth, full, z, huge, h.1.1, h.1.2.1, size, dbl, bytes, positive,
             larger, room, inc, h.1.live live]
    · have copied := Buf.copyPrefix_ok (Buf.zero_ok bytes) h.2
        (show a.p_s.f_len ≤ a.p_s.f_data.buf.size by omega)
      exact ⟨⟨Heap.installed_ok _ (Buf.ok_put copied _ hx) positive, by
        change a.p_s.f_len + 1 ≤ maxWord; omega, max⟩, by
          exact ⟨by change a.p_s.f_len + 1 ≤ growth a.p_s.f_cap; omega, rfl⟩⟩
    · rw [post, if_pos full, if_neg (by simp [huge])]
      exact ⟨rfl, rfl, kept_grown a⟩

end F_push

namespace F_pop

theorem removed (a : Args) (pos : 0 < a.p_s.f_len) :
    contents a.p_s = contents (popped a).p_s ++ [(popped a).p_out.data 0] := by
  simp only [popped, contents, Buf.put_same]
  have last := List.range_succ (n := a.p_s.f_len - 1)
  rw [show (a.p_s.f_len - 1).succ = a.p_s.f_len by omega] at last
  rw [last, List.map_append, List.map_singleton]

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  have ⟨len, size⟩ := hv.1.2
  by_cases empty : a.p_s.f_len = 0
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · simp [post, init, empty]
  have pos : 1 ≤ a.p_s.f_len := by omega
  have slot : a.p_s.f_len - 1 < a.p_s.f_data.buf.size := by omega
  have cap := hv.1.1.2.2
  refine ⟨0, init (popped a) permit, true, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.assign, CL.sub, CL.store, Heap.load, empty, pos, slot, h.1.1, hv.2.2, popped]
  · exact ⟨⟨h, by change a.p_s.f_len - 1 ≤ maxWord; omega, cap⟩,
      by change a.p_s.f_len - 1 ≤ a.p_s.f_cap; omega, size⟩
  · rw [post, if_neg empty]
    exact ⟨rfl, rfl, removed a pos⟩

end F_pop

namespace F_destroy

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  refine ⟨0, init (drained a) permit, true, ?_, ?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  · by_cases z : a.p_s.f_data.buf.size = 0
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.assign, Heap.free, Heap.clear,
            h.1.1, h.1.2.1, z, drained, h.1.empty z]
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.assign, Heap.free, Heap.clear,
            h.1.1, h.1.2.1, z, drained, h.1.live z]
  · exact ⟨⟨Heap.empty_ok _, Nat.zero_le _, Nat.zero_le _⟩, Nat.le_refl _, rfl⟩

end F_destroy

theorem checked_push : F_push.Claim := F_push.proved
theorem possible_push : ∃ a : F_push.Args, F_push.valid a := F_push.witness
#print axioms checked_push
#print axioms possible_push
theorem checked_pop : F_pop.Claim := F_pop.proved
theorem possible_pop : ∃ a : F_pop.Args, F_pop.valid a := F_pop.witness
#print axioms checked_pop
#print axioms possible_pop
theorem checked_destroy : F_destroy.Claim := F_destroy.proved
theorem possible_destroy : ∃ a : F_destroy.Args, F_destroy.valid a := F_destroy.witness
#print axioms checked_destroy
#print axioms possible_destroy
inductive Request where
  | q_push (a : F_push.Args) (p : Bool) (h : F_push.allowed a)
  | q_pop (a : F_pop.Args) (p : Bool) (h : F_pop.allowed a)
  | q_destroy (a : F_destroy.Args) (p : Bool) (h : F_destroy.allowed a)
inductive Executes : Obj → Request → Obj → Prop where
  | do_push (s : Obj) (a : F_push.Args) (p : Bool) (h : F_push.allowed a) (fuel : Nat) (t : F_push.State) (r : Bool)
      (run : F_push.body fuel (F_push.init {a with p_s := s} p) = some (t, some r))
      (spec : F_push.post {a with p_s := s} t.a p r) :
      Executes s (.q_push a p h) t.a.p_s
  | do_pop (s : Obj) (a : F_pop.Args) (p : Bool) (h : F_pop.allowed a) (fuel : Nat) (t : F_pop.State) (r : Bool)
      (run : F_pop.body fuel (F_pop.init {a with p_s := s} p) = some (t, some r))
      (spec : F_pop.post {a with p_s := s} t.a p r) :
      Executes s (.q_pop a p h) t.a.p_s
  | do_destroy (s : Obj) (a : F_destroy.Args) (p : Bool) (h : F_destroy.allowed a) (fuel : Nat) (t : F_destroy.State) (r : Bool)
      (run : F_destroy.body fuel (F_destroy.init {a with p_s := s} p) = some (t, some r))
      (spec : F_destroy.post {a with p_s := s} t.a p r) :
      Executes s (.q_destroy a p h) t.a.p_s
theorem execute (s : Obj) (hs : Good s) (q : Request) :
    ∃ t, Executes s q t ∧ Good t := by
  cases q with
  | q_push a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_push {a with p_s := s} p ⟨hs, h⟩
    exact ⟨_, .do_push s a p h f t r run spec, ok⟩
  | q_pop a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_pop {a with p_s := s} p ⟨hs, h⟩
    exact ⟨_, .do_pop s a p h f t r run spec, ok⟩
  | q_destroy a p h =>
    obtain ⟨f, t, r, run, ok, spec, _⟩ := checked_destroy {a with p_s := s} p ⟨hs, h⟩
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
      Good u.a.p_s ∧ F_destroy.post ⟨t⟩ u.a true r ∧ Drained u.a.p_s := by
  obtain ⟨t, trace, ok⟩ := run_trace qs Obj.empty good_empty
  obtain ⟨fuel, u, r, run, h⟩ := checked_destroy ⟨t⟩ true ⟨ok, trivial⟩
  exact ⟨t, fuel, u, r, trace, ok, run, h⟩
#print axioms lifetime
end Project
