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
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord
def Obj.issued (o : Obj) : Nat := o.f_keys.issued + o.f_values.issued + o.cancelled
def Obj.released (o : Obj) : Nat := o.f_keys.released + o.f_values.released + o.cancelled
abbrev Permit := Nat → Bool
def Obj.live (o : Obj) : Nat := o.f_keys.ownerCount + o.f_values.ownerCount
def Drained (o : Obj) : Prop := o.f_keys.buf.size = 0 ∧ o.f_values.buf.size = 0 ∧ o.issued = o.released
namespace F_table_put
structure Args where
  p_t : Obj
  p_k : Nat
  p_v : Nat
def allowed (a : Args) : Prop := a.p_k ≤ maxWord ∧ a.p_v ≤ maxWord
def sample : Args := ⟨Obj.empty, 0, 0⟩
end F_table_put

namespace F_table_get
structure Args where
  p_t : Obj
  p_k : Nat
  p_out : CL.Buf
def allowed (a : Args) : Prop := a.p_k ≤ maxWord ∧ (a.p_out.ok ∧ 0 < a.p_out.size)
def sample : Args := ⟨Obj.empty, 0, Buf.zero 1⟩
end F_table_get

namespace F_table_destroy
structure Args where
  p_t : Obj
def allowed (_a : Args) : Prop := True
def sample : Args := ⟨Obj.empty⟩
end F_table_destroy

-- Bucket k % 64 consists of slots k % 64, k % 64 + 64, ...
-- Every occupied slot belongs to its bucket. Earlier slots in the same
-- bucket must be nonempty and must not already contain that key.
def Arranged (b : Buf) (n : Nat) : Prop :=
  ∀ j, j < n → b.data j ≠ 0 →
    b.data j % 64 = j % 64 ∧
    ∀ z, z < j → z % 64 = j % 64 → b.data z ≠ 0 ∧ b.data z ≠ b.data j

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_cap % 64 = 0 ∧ Arranged o.f_keys.buf o.f_cap

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Arranged]

-- Abstract map membership ignores physical layout, capacity and probe order.
def Maps (o : Obj) (key value : Nat) : Prop :=
  key ≠ 0 ∧ ∃ j, j < o.f_cap ∧ o.f_keys.buf.data j = key ∧ o.f_values.buf.data j = value

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Scanned (o : Obj) (k i : Nat) : Prop :=
  i % 64 = k % 64 ∧ i < o.f_cap + 64 ∧
  ∀ z, z < i → z % 64 = k % 64 → o.f_keys.buf.data z ≠ 0 ∧ o.f_keys.buf.data z ≠ k

def Stop (o : Obj) (k i : Nat) : Prop :=
  Scanned o k i ∧ (i < o.f_cap → o.f_keys.buf.data i = 0 ∨ o.f_keys.buf.data i = k)

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  ∀ j, j < o.f_cap → j % 64 = k % 64 →
    o.f_keys.buf.data j ≠ 0 ∧ o.f_keys.buf.data j ≠ k

def nextSize (n : Nat) : Nat := if n = 0 then 64 else n * 2

def change (h : Heap) (i x : Nat) : Heap := {h with buf := h.buf.put i x}

def writeAt (o : Obj) (i k v : Nat) : Obj :=
  ⟨change o.f_keys i k, change o.f_values i v, o.f_cap, o.cancelled⟩

def migrate (h : Heap) (n : Nat) : Heap :=
  ⟨h.issued+1, h.issued, (Buf.zero (nextSize n)).copyPrefix h.buf n, none, false⟩

def grown (o : Obj) : Obj :=
  ⟨migrate o.f_keys o.f_cap, migrate o.f_values o.f_cap, nextSize o.f_cap, o.cancelled⟩

def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ ∀ y, ¬ Maps a.p_t a.p_k y
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _⟩ := h.1
  have b0 := f0.1.count
  have b1 := f1.1.count
  unfold Obj.issued Obj.released Obj.live Heap.ownerCount
  omega
namespace F_table_put
def valid (a : Args) : Prop := Good a.p_t ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Permit
  v_i : Nat
  v_n : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.both (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (64 : Nat))))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (64 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.a.p_t.f_cap)) s).bind (fun n => s.a.p_t.f_keys.copy n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.a.p_t.f_cap)) s).bind (fun n => s.a.p_t.f_values.copy n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))))))))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.lit (64 : Nat))))
    (CL.seq (CL.loop cond1 step1)
    rest1)))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r)
end F_table_put

namespace F_table_get
def valid (a : Args) : Prop := Good a.p_t ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Permit
  v_i : Nat
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.both (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (64 : Nat))))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.either (CL.ge (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.lit (64 : Nat))))
    (CL.seq (CL.loop cond1 step1)
    rest1)))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r)
end F_table_get

namespace F_table_destroy
def valid (a : Args) : Prop := Good a.p_t ∧ allowed a
theorem witness : ∃ a : Args, valid a := by
  refine ⟨sample, good_empty, ?_⟩
  simp [allowed, sample, CL.Buf.ok, CL.maxWord]
structure State where
  a : Args
  permit : Permit
def init (a : Args) (permit : Permit) : State := ⟨a, permit⟩
def body : CL.Cmd State Bool :=
  (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.clear).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.clear).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy

theorem needs_iff (o : Obj) (k i : Nat) (stop : Stop o k i) :
    NeedsGrowth o k ↔ i ≥ o.f_cap := by
  constructor
  · intro need
    apply Nat.le_of_not_gt
    intro small
    have lt : i < o.f_cap := by omega
    have pair := need i lt stop.1.1
    exact (stop.2 lt).elim pair.1 pair.2
  · intro bound j hj residue
    exact stop.1.2.2 j (by omega) residue

-- No two occupied positions can represent the same key.
theorem maps_unique {o : Obj} (h : Good o) {k x y : Nat}
    (hx : Maps o k x) (hy : Maps o k y) : x = y := by
  obtain ⟨nz, i, hi, ki, vi⟩ := hx
  obtain ⟨_, j, hj, kj, vj⟩ := hy
  have a := h.2.2.2.2 i hi (ki ▸ nz)
  have b := h.2.2.2.2 j hj (kj ▸ nz)
  have same : i % 64 = j % 64 := by rw [← a.1, ← b.1, ki, kj]
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((b.2 i lt same).2 (ki.trans kj.symm))
  · subst j
    exact vi.symm.trans vj
  · exact False.elim ((a.2 j gt same.symm).2 (kj.trans ki.symm))

theorem miss_at_stop {o : Obj} {k i : Nat} (ho : Good o) (stop : Stop o k i)
    (miss : i < o.f_cap → o.f_keys.buf.data i = 0) : ∀ v, ¬ Maps o k v := by
  rintro v ⟨nz, j, hj, key, _⟩
  have atJ := ho.2.2.2.2 j hj (by rwa [key])
  have residue : k % 64 = j % 64 := by rw [← key]; exact atJ.1
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact (stop.1.2.2 j lt residue.symm).2 key
  · subst j
    exact nz (key.symm.trans (miss hj))
  · exact (atJ.2 i gt (stop.1.1.trans residue)).1 (miss (by omega))

def advance (o : Obj) (k i : Nat) : Prop :=
  i < o.f_cap ∧ o.f_keys.buf.data i ≠ 0 ∧ o.f_keys.buf.data i ≠ k

instance (o : Obj) (k i : Nat) : Decidable (advance o k i) := by
  unfold advance
  infer_instance

theorem safe_stride {o : Obj} {k i : Nat} (ho : Good o) (h : advance o k i) :
    i + 64 ≤ maxWord := by
  have bound := ho.1.1.2.1
  have size := ho.2.1
  have hi := h.1
  unfold maxWord at *
  omega

-- A single argument for probe termination is used by insertion and retrieval.
theorem probe_total {S : Type} (o : Obj) (k : Nat)
    (state : Nat → S) (index : S → Nat) (idx : ∀ i, index (state i) = i)
    (guard : CL.Expr S Bool) (step rest : CL.Cmd S Bool) (q : S → Bool → Prop)
    (test : ∀ i, guard (state i) = some (decide (advance o k i)))
    (next : ∀ i, advance o k i → ∀ f, step f (state i) = some (state (i+64), none))
    (finish : ∀ i, Stop o k i → ∀ f, ∃ t r, rest f (state i) = some (t, some r) ∧ q t r) :
    CL.Total (CL.seq (CL.loop guard step) rest) (state (k % 64)) q := by
  apply CL.total_loop _ _ _ (fun s => ∃ i, s = state i ∧ Scanned o k i)
    (fun s => o.f_cap - index s)
  · rintro _ ⟨i,rfl,_⟩
    exact ⟨_,test i⟩
  · rintro _ ⟨i,rfl,hash,_,earlier⟩ active f _
    have take : advance o k i := by simpa [test] using active
    have bound := take.1
    refine ⟨state (i+64), next i take f, ⟨i+64,rfl,?_,?_,?_⟩,?_⟩
    · omega
    · omega
    · intro z hz same
      by_cases before : z < i
      · exact earlier z before same
      · have atI : z = i := by omega
        rw [atI]
        exact take.2
    · rw [idx,idx]
      omega
  · rintro _ ⟨i,rfl,hi⟩ done f
    have no : ¬ advance o k i := by simpa [test] using done
    apply finish i _ f
    refine ⟨hi, ?_⟩
    intro inside
    by_cases empty : o.f_keys.buf.data i = 0
    · exact Or.inl empty
    · exact Or.inr (Classical.byContradiction fun ne => no ⟨inside,empty,ne⟩)
  · refine ⟨k % 64, rfl, by omega, by omega, ?_⟩
    intro z hz same
    omega

namespace F_table_get
theorem finish (a : Args) (p : Permit) (i : Nat) (hv : valid a) (hk : a.p_k ≠ 0)
    (stop : Stop a.p_t a.p_k i) (fuel : Nat) :
    ∃ t r, rest1 fuel {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r) := by
  let here := {init a p with v_i := i}
  by_cases beyond : i ≥ a.p_t.f_cap
  · exact ⟨here,false, by
      simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.either, CL.lit, CL.ret, beyond],
      hv.1, rfl, miss_at_stop hv.1 stop (by intro inside; omega)⟩
  have inside : i < a.p_t.f_cap := by omega
  have ki := Nat.lt_of_lt_of_eq inside hv.1.2.1.symm
  have vi := Nat.lt_of_lt_of_eq inside hv.1.2.2.1.symm
  have readK := Heap.load_live hv.1.1.1.1.1 ki
  have readV := Heap.load_live hv.1.1.2.1.1.1 vi
  by_cases empty : a.p_t.f_keys.buf.data i = 0
  · exact ⟨here,false, by
      simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.eq, CL.either, CL.lit,
            CL.ret, beyond, readK, empty], hv.1, rfl, miss_at_stop hv.1 stop (fun _ => empty)⟩
  have avail : 0 < a.p_out.size := hv.2.2.2
  let v := a.p_t.f_values.buf.data i
  refine ⟨{here with a := {a with p_out := a.p_out.put 0 v}},true,?_, hv.1,?_⟩
  · simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.eq, CL.either, CL.lit,
          CL.ret, CL.store, CL.skip, beyond, readK, readV, empty, avail, v]
  · simp only [post, if_true, Buf.put_same]
    exact ⟨⟨hk,i,inside,(stop.2 inside).resolve_left empty,rfl⟩,trivial⟩
end F_table_get

-- Share the termination argument without assuming any particular suffix.
namespace F_table_get
theorem by_probe (finishOk : ∀ (a : Args) (p : Permit) (i : Nat), valid a → a.p_k ≠ 0 →
    Stop a.p_t a.p_k i → ∀ f, ∃ t r, rest1 f {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r)) : Claim := by
  intro a p hv
  by_cases zero : a.p_k = 0
  · refine ⟨0, init a p, false, ?_, hv.1, ?_⟩
    · simp [init, body, CL.seq, CL.branch, CL.get, CL.eq, CL.ret, CL.lit, zero]
    · simp [init, post, Maps, zero]
  unfold body
  apply CL.total_seq (t := init a p)
  · intro f
    simp [init, CL.branch, CL.get, CL.eq, CL.lit, zero, CL.skip]
  apply CL.total_seq (t := {init a p with v_i := a.p_k % 64})
  · intro f
    simp [CL.assign, CL.umod, CL.get, CL.lit, init]
  apply probe_total a.p_t a.p_k (fun i => {init a p with v_i := i}) State.v_i
    (fun _ => rfl) cond1 step1 rest1
  · intro i
    by_cases inside : i < a.p_t.f_cap
    · have read := Heap.load_live hv.1.1.1.1.1 (Nat.lt_of_lt_of_eq inside hv.1.2.1.symm)
      by_cases empty : a.p_t.f_keys.buf.data i = 0 <;>
        simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside, read, empty]
    · simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside]
  · intro i take f
    simp [step1, CL.assign, CL.get, CL.add, CL.lit, safe_stride hv.1 take]
  · exact fun i stop => finishOk a p i hv zero stop
end F_table_get
namespace F_table_put
theorem by_probe (finishOk : ∀ (a : Args) (p : Permit) (i : Nat), valid a → a.p_k ≠ 0 →
    Stop a.p_t a.p_k i → ∀ f, ∃ t r, rest1 f {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r)) : Claim := by
  intro a p hv
  by_cases zero : a.p_k = 0
  · refine ⟨0, init a p, false, ?_, hv.1, ?_⟩
    · simp [init, body, CL.seq, CL.branch, CL.get, CL.eq, CL.ret, CL.lit, zero]
    · simp [init, post, Maps, zero]
  unfold body
  apply CL.total_seq (t := init a p)
  · intro f
    simp [init, CL.branch, CL.get, CL.eq, CL.lit, zero, CL.skip]
  apply CL.total_seq (t := {init a p with v_i := a.p_k % 64})
  · intro f
    simp [CL.assign, CL.umod, CL.get, CL.lit, init]
  apply probe_total a.p_t a.p_k (fun i => {init a p with v_i := i}) State.v_i
    (fun _ => rfl) cond1 step1 rest1
  · intro i
    by_cases inside : i < a.p_t.f_cap
    · have read := Heap.load_live hv.1.1.1.1.1 (Nat.lt_of_lt_of_eq inside hv.1.2.1.symm)
      by_cases empty : a.p_t.f_keys.buf.data i = 0 <;>
        simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside, read, empty]
    · simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside]
  · intro i take f
    simp [step1, CL.assign, CL.get, CL.add, CL.lit, safe_stride hv.1 take]
  · exact fun i stop => finishOk a p i hv zero stop
end F_table_put
namespace F_table_get
theorem proved : Claim := by_probe finish
end F_table_get

-- A stopped probe has found either the key itself or the first empty slot.
-- No other slot can hold the key: an earlier one was scanned, and a later
-- one would require the stopping slot to be both filled and different.
private theorem map8_other (o : Obj) (k i j : Nat) (ho : Good o)
    (hk : k ≠ 0) (stop : Stop o k i) (inside : i < o.f_cap)
    (hj : j < o.f_cap) (ne : j ≠ i) : o.f_keys.buf.data j ≠ k := by
  intro found
  obtain ⟨lane, before⟩ := ho.2.2.2.2 j hj (by rw [found]; exact hk)
  rw [found] at lane before
  by_cases early : j < i
  · exact (stop.1.2.2 j early lane.symm).2 found
  · obtain ⟨occupied, different⟩ := before i (by omega) (stop.1.1.trans lane)
    exact different ((stop.2 inside).resolve_left occupied)

private theorem map8_arranged (o : Obj) (k i : Nat) (ho : Good o)
    (hk : k ≠ 0) (stop : Stop o k i) (inside : i < o.f_cap) :
    Arranged (o.f_keys.buf.put i k) o.f_cap := by
  intro j hj occupied
  by_cases here : j = i
  · subst j
    rw [Buf.put_same]
    refine ⟨stop.1.1.symm, ?_⟩
    intro z hz lane
    rw [Buf.put_other _ _ _ _ (Nat.ne_of_lt hz)]
    exact stop.1.2.2 z hz (lane.trans stop.1.1)
  · rw [Buf.put_other _ _ _ _ here] at occupied ⊢
    obtain ⟨bucket, old⟩ := ho.2.2.2.2 j hj occupied
    refine ⟨bucket, ?_⟩
    intro z hz lane
    by_cases touched : z = i
    · subst z
      rw [Buf.put_same]
      exact ⟨hk, Ne.symm (map8_other o k i j ho hk stop inside hj here)⟩
    · rw [Buf.put_other _ _ _ _ touched]
      exact old z hz lane

theorem write_correct (o : Obj) (k v i : Nat) (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (stop : Stop o k i) (inside : i < o.f_cap) :
    Good (writeAt o i k v) ∧ Updated o (writeAt o i k v) k v := by
  obtain ⟨keys, vals, cap⟩ := ho.1
  obtain ⟨ks, vs, multiple, _⟩ := ho.2
  constructor
  · exact ⟨⟨⟨keys.1, Buf.ok_put keys.2 i kw⟩, ⟨vals.1, Buf.ok_put vals.2 i vw⟩, cap⟩,
      ks, vs, multiple, map8_arranged o k i ho hk stop inside⟩
  · intro x y
    simp only [Maps, writeAt, Project.change]
    constructor
    · rintro ⟨nonzero, j, hj, key, value⟩
      by_cases here : j = i
      · subst j
        rw [Buf.put_same] at key value
        exact Or.inl ⟨key.symm, value.symm⟩
      · rw [Buf.put_other _ _ _ _ here] at key value
        have different := map8_other o k i j ho hk stop inside hj here
        exact Or.inr ⟨fun h => different (key.trans h), nonzero, j, hj, key, value⟩
    · rintro (⟨rfl, rfl⟩ | ⟨other, nonzero, j, hj, key, value⟩)
      · exact ⟨hk, i, inside, Buf.put_same _ _ _, Buf.put_same _ _ _⟩
      · have untouched : j ≠ i := by
          intro same
          subst j
          rcases stop.2 inside with empty | found
          · exact nonzero (key.symm.trans empty)
          · exact other (key.symm.trans found)
        refine ⟨nonzero, j, hj, ?_, ?_⟩
        · rw [Buf.put_other _ _ _ _ untouched, key]
        · rw [Buf.put_other _ _ _ _ untouched, value]

-- Migration copies all old slots to the same indices. The newly added
-- buckets contain zero sentinels, so they introduce no bindings.
private theorem map8_room (o : Obj) (ho : Good o) :
    o.f_cap + 64 ≤ nextSize o.f_cap := by
  have multiple := ho.2.2.2.1
  unfold nextSize
  split <;> omega

private theorem map8_good (o : Obj) (ho : Good o)
    (small : o.f_cap ≤ 1152921504606846975) : Good (grown o) := by
  obtain ⟨keys, vals, _⟩ := ho.1
  obtain ⟨ks, vs, multiple, old⟩ := ho.2
  have room := map8_room o ho
  have bytes : nextSize o.f_cap ≤ maxWord / 8 := by
    unfold nextSize maxWord
    split <;> omega
  have pos : 0 < nextSize o.f_cap := by omega
  have kc := Buf.copyPrefix_ok (Buf.zero_ok bytes) keys.2 (Nat.le_of_eq ks.symm)
  have vc := Buf.copyPrefix_ok (Buf.zero_ok bytes) vals.2 (Nat.le_of_eq vs.symm)
  refine ⟨⟨Heap.installed_ok _ kc pos, Heap.installed_ok _ vc pos, ?_⟩, rfl, rfl, ?_, ?_⟩
  · change nextSize o.f_cap ≤ maxWord
    omega
  · change nextSize o.f_cap % 64 = 0
    unfold nextSize
    split <;> omega
  · intro j bound occupied
    by_cases prior : j < o.f_cap
    · simp only [grown, migrate, Buf.copyPrefix_data, if_pos prior] at occupied ⊢
      obtain ⟨lane, before⟩ := old j prior occupied
      refine ⟨lane, ?_⟩
      intro z hz hzlane
      have inside : z < o.f_cap := by omega
      simpa only [if_pos inside] using before z hz hzlane
    · simp [grown, migrate, prior] at occupied

private theorem map8_maps (o : Obj) (ho : Good o) (x y : Nat) :
    Maps (grown o) x y ↔ Maps o x y := by
  have room := map8_room o ho
  simp only [Maps, grown, migrate, Buf.copyPrefix_data, Buf.zero_data]
  constructor
  · rintro ⟨nonzero, j, _, key, value⟩
    by_cases old : j < o.f_cap
    · rw [if_pos old] at key value
      exact ⟨nonzero, j, old, key, value⟩
    · rw [if_neg old] at key
      exact False.elim (nonzero key.symm)
  · rintro ⟨nonzero, j, hj, key, value⟩
    exact ⟨nonzero, j, by omega, by rw [if_pos hj, key], by rw [if_pos hj, value]⟩

private theorem map8_stop (o : Obj) (k i : Nat) (ho : Good o)
    (stop : Stop o k i) (outside : i ≥ o.f_cap) : Stop (grown o) k i := by
  obtain ⟨⟨lane, bound, earlier⟩, _⟩ := stop
  have room := map8_room o ho
  refine ⟨⟨lane, ?_, ?_⟩, ?_⟩
  · change i < nextSize o.f_cap + 64
    omega
  · intro z hz hzlane
    -- A previous same-bucket slot is at least 64 words before i.
    have prior : z < o.f_cap := by omega
    simpa only [grown, migrate, Buf.copyPrefix_data, if_pos prior] using earlier z hz hzlane
  · intro _
    left
    simp [grown, migrate, Nat.not_lt.mpr outside]

theorem grow_correct (o : Obj) (k v i : Nat) (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (stop : Stop o k i)
    (outside : i ≥ o.f_cap) (small : o.f_cap ≤ 1152921504606846975) :
    i < nextSize o.f_cap ∧ Good (writeAt (grown o) i k v) ∧
      Updated o (writeAt (grown o) i k v) k v := by
  have slot : i < nextSize o.f_cap := Nat.lt_of_lt_of_le stop.1.2.1 (map8_room o ho)
  obtain ⟨valid, updated⟩ := write_correct (grown o) k v i (map8_good o ho small)
    hk kw vw (map8_stop o k i ho stop outside) slot
  refine ⟨slot, valid, ?_⟩
  intro x y
  rw [updated x y, map8_maps o ho x y]

namespace F_table_put

theorem finish (a : Args) (p : Permit) (i : Nat) (hv : valid a) (hk : a.p_k ≠ 0)
    (stop : Stop a.p_t a.p_k i) (fuel : Nat) :
    ∃ t r, rest1 fuel {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r) := by
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  have need := needs_iff _ _ _ stop
  by_cases outside : i ≥ a.p_t.f_cap
  case neg =>
    have inside : i < a.p_t.f_cap := by omega
    obtain ⟨good, updated⟩ := write_correct _ _ _ _ hv.1 hk hv.2.1 hv.2.2 stop inside
    let t := {a with p_t := writeAt a.p_t i a.p_k a.p_v}
    refine ⟨⟨t,p,i,0,false,false⟩,true,?_,good,?_⟩
    · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.ret, CL.lit,
        outside, Heap.store, ha.1.1, hb.1.1, ks, vs, inside, t, writeAt, change]
    · rw [post, if_neg hk, if_neg (fun h => outside (need.mp h))]
      exact ⟨rfl,updated,rfl,rfl,rfl⟩
  have grow := need.mpr outside
  by_cases huge : a.p_t.f_cap > 1152921504606846975
  · refine ⟨{init a p with v_i := i},false,?_,hv.1,?_⟩
    · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.get, CL.ret, CL.lit,
        outside, huge]
    · rw [post, if_neg hk, if_pos grow, if_pos (Or.inl huge)]
      exact ⟨rfl,rfl⟩
  have dbl : a.p_t.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have larger : a.p_t.f_cap < nextSize a.p_t.f_cap := by
    unfold nextSize
    split <;> omega
  have bytes : nextSize a.p_t.f_cap ≤ maxWord / 8 := by
    unfold nextSize maxWord
    split <;> omega
  have positive : 0 < nextSize a.p_t.f_cap := by omega
  cases first : p 0 with
  | false =>
    refine ⟨⟨a,p,i,nextSize a.p_t.f_cap,false,false⟩,false,?_,hv.1,?_⟩
    · by_cases z : a.p_t.f_cap = 0
      · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
          CL.assign, CL.skip, Heap.alloc, first, nextSize, z, ha.1.2.1, maxWord]
        rw [← z]
      · simp [nextSize,z] at bytes positive
        simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
          CL.assign, CL.skip, CL.mul, Heap.alloc, first, nextSize, outside, huge, z,
          ha.1.2.1, dbl, bytes, positive]
    · rw [post, if_neg hk, if_pos grow, if_pos (Or.inr first)]
      exact ⟨rfl,rfl⟩
  | true =>
    have both : ¬ (a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false) := by simp [huge, first]
    cases second : p 1 with
    | false =>
      let t := {a with p_t := rollback a.p_t}
      refine ⟨⟨t,p,i,nextSize a.p_t.f_cap,true,false⟩,false,?_,hv.1,?_⟩
      · by_cases z : a.p_t.f_cap = 0
        · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, Heap.alloc, first, second, nextSize, z, ha.1.2.1, hb.1.2.1,
            Heap.discard_pending ha.1.2.1, t, rollback, maxWord]
        · simp [nextSize,z] at bytes positive
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, CL.mul, Heap.alloc, first, second, nextSize, outside, huge, z,
            ha.1.2.1, hb.1.2.1, Heap.discard_pending ha.1.2.1, t, rollback, dbl, bytes, positive]
      · rw [post, if_neg hk, if_pos grow, if_neg both, if_neg (by simp [second])]
        simp [t, rollback, Obj.issued, Obj.released, Nat.add_assoc]
    | true =>
      obtain ⟨slot, good, updated⟩ := grow_correct _ _ _ _ hv.1 hk hv.2.1 hv.2.2 stop
        outside (by omega)
      let t := {a with p_t := writeAt (grown a.p_t) i a.p_k a.p_v}
      refine ⟨⟨t,p,i,nextSize a.p_t.f_cap,true,true⟩,true,?_,good,?_⟩
      · by_cases z : a.p_t.f_cap = 0
        · simp [nextSize, z] at slot
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
            first, second, ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ks, vs, t, writeAt, change,
            grown, migrate, nextSize, ha.1.count, hb.1.count, z, slot, maxWord]
        · have room := Nat.le_of_lt larger
          simp [nextSize,z] at bytes positive slot room
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, CL.mul, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
            first, second, ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ks, vs, t, writeAt, change,
            grown, migrate, nextSize, ha.1.count, hb.1.count, z, slot, room, dbl, outside,
            huge, bytes, positive]
      · rw [post, if_neg hk, if_pos grow, if_neg both, if_pos second]
        refine ⟨rfl, updated, rfl, ?_, rfl⟩
        simp [t, writeAt, grown, change, migrate, Obj.issued]
        omega

end F_table_put

namespace F_table_destroy

theorem proved : Claim := by
  intro a p hv
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  let drained := fun h : Heap => (⟨h.issued,h.issued,Buf.zero 0,none,false⟩ : Heap)
  let t : Args := ⟨⟨drained a.p_t.f_keys,drained a.p_t.f_values,0,a.p_t.cancelled⟩⟩
  refine ⟨0,init t p,true,?_,?_,?_,?_⟩
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [body, init, CL.seq, CL.ret, CL.lit, CL.assign, Heap.free, Heap.clear,
        ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ha.1.count, hb.1.count, ks, vs, z, t, drained]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _, Nat.zero_le _⟩, initial⟩
  · simp [post, init, t, drained, Obj.issued, Obj.released, Maps]
  · exact ⟨rfl,rfl,rfl⟩

end F_table_destroy

namespace F_table_put
theorem proved : Claim := by_probe finish

-- The failure after one successful allocation is atomic for the caller.
-- The history records that one short-lived block was allocated and freed.
theorem second_failure (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (need : NeedsGrowth a.p_t a.p_k) (small : a.p_t.f_cap ≤ 1152921504606846975)
    (first : p 0 = true) (second : p 1 = false) :
    ∃ f t, body f (init a p) = some (t, some false) ∧ Good t.a.p_t ∧
      t.a = {a with p_t := rollback a.p_t} ∧
      t.a.p_t.f_keys = a.p_t.f_keys ∧ t.a.p_t.f_values = a.p_t.f_values ∧
      t.a.p_t.f_cap = a.p_t.f_cap ∧
      t.a.p_t.issued = a.p_t.issued + 1 ∧ t.a.p_t.released = a.p_t.released + 1 := by
  obtain ⟨f,t,r,run,ok,result⟩ := proved a p hv
  simp only [post, if_neg hk, if_pos need, Nat.not_lt.mpr small, first, second,
    Bool.true_eq_false, Bool.false_eq_true, or_self, if_false] at result
  obtain ⟨rfl,eq,counts⟩ := result
  exact ⟨f,t,run,ok,eq,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,counts⟩
end F_table_put

theorem checked_table_put : F_table_put.Claim := F_table_put.proved
theorem possible_table_put : ∃ a : F_table_put.Args, F_table_put.valid a := F_table_put.witness
#print axioms checked_table_put
#print axioms possible_table_put
theorem checked_table_get : F_table_get.Claim := F_table_get.proved
theorem possible_table_get : ∃ a : F_table_get.Args, F_table_get.valid a := F_table_get.witness
#print axioms checked_table_get
#print axioms possible_table_get
theorem checked_table_destroy : F_table_destroy.Claim := F_table_destroy.proved
theorem possible_table_destroy : ∃ a : F_table_destroy.Args, F_table_destroy.valid a := F_table_destroy.witness
#print axioms checked_table_destroy
#print axioms possible_table_destroy
inductive Request where
  | q_table_put (a : F_table_put.Args) (p : Permit) (h : F_table_put.allowed a)
  | q_table_get (a : F_table_get.Args) (p : Permit) (h : F_table_get.allowed a)
  | q_table_destroy (a : F_table_destroy.Args) (p : Permit) (h : F_table_destroy.allowed a)
inductive Executes : Obj → Request → Obj → Prop where
  | do_table_put (s : Obj) (a : F_table_put.Args) (p : Permit) (h : F_table_put.allowed a) (fuel : Nat) (t : F_table_put.State) (r : Bool)
      (run : F_table_put.body fuel (F_table_put.init {a with p_t := s} p) = some (t, some r))
      (spec : F_table_put.post {a with p_t := s} t.a p r) :
      Executes s (.q_table_put a p h) t.a.p_t
  | do_table_get (s : Obj) (a : F_table_get.Args) (p : Permit) (h : F_table_get.allowed a) (fuel : Nat) (t : F_table_get.State) (r : Bool)
      (run : F_table_get.body fuel (F_table_get.init {a with p_t := s} p) = some (t, some r))
      (spec : F_table_get.post {a with p_t := s} t.a p r) :
      Executes s (.q_table_get a p h) t.a.p_t
  | do_table_destroy (s : Obj) (a : F_table_destroy.Args) (p : Permit) (h : F_table_destroy.allowed a) (fuel : Nat) (t : F_table_destroy.State) (r : Bool)
      (run : F_table_destroy.body fuel (F_table_destroy.init {a with p_t := s} p) = some (t, some r))
      (spec : F_table_destroy.post {a with p_t := s} t.a p r) :
      Executes s (.q_table_destroy a p h) t.a.p_t
theorem execute (s : Obj) (hs : Good s) (q : Request) :
    ∃ t, Executes s q t ∧ Good t := by
  cases q with
  | q_table_put a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_table_put {a with p_t := s} p ⟨hs, h⟩
    exact ⟨_, .do_table_put s a p h f t r run spec, ok⟩
  | q_table_get a p h =>
    obtain ⟨f, t, r, run, ok, spec⟩ := checked_table_get {a with p_t := s} p ⟨hs, h⟩
    exact ⟨_, .do_table_get s a p h f t r run spec, ok⟩
  | q_table_destroy a p h =>
    obtain ⟨f, t, r, run, ok, spec, _⟩ := checked_table_destroy {a with p_t := s} p ⟨hs, h⟩
    exact ⟨_, .do_table_destroy s a p h f t r run spec, ok⟩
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
      F_table_destroy.body fuel (F_table_destroy.init ⟨t⟩ (fun _ => true)) = some (u, some r) ∧
      Good u.a.p_t ∧ F_table_destroy.post ⟨t⟩ u.a (fun _ => true) r ∧ Drained u.a.p_t := by
  obtain ⟨t, trace, ok⟩ := run_trace qs Obj.empty good_empty
  obtain ⟨fuel, u, r, run, h⟩ := checked_table_destroy ⟨t⟩ (fun _ => true) ⟨ok, trivial⟩
  exact ⟨t, fuel, u, r, trace, ok, run, h⟩
#print axioms lifetime
#print axioms accounted
end Project
