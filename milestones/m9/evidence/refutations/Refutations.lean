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
namespace Case_abandoned_fresh
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def specimen : Args := ⟨Obj.empty, 30, 9⟩
theorem admissible : valid specimen := ⟨good_empty, by unfold allowed; decide⟩

def decision : Permit := fun i => decide (i = 0)

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  have closed : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_keys.tmp.isNone = true)
      (body f (init specimen decision)) := by
    rw [run]
    exact congrArg Option.isNone ok.1.1.1.1.2.1
  change false = true at closed
  contradiction

#print axioms refuted
end Project.F_table_put
end Case_abandoned_fresh

namespace Case_double_discard
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool))))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def specimen : Args := ⟨Obj.empty, 30, 9⟩
theorem admissible : valid specimen := ⟨good_empty, by unfold allowed; decide⟩

def decision : Permit := fun i => decide (i = 0)

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  change none = some (t,some r) at run
  contradiction

#print axioms refuted
end Project.F_table_put
end Case_double_discard

namespace Case_unchecked_second
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2)))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun i => decide (i = 0)

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  cases f with
                  | zero =>
                    change none = some (t,some r) at run
                    contradiction
                  | succ f =>
                    cases f with
                    | zero =>
                      change none = some (t,some r) at run
                      contradiction
                    | succ f =>
                      cases f with
                      | zero =>
                        change none = some (t,some r) at run
                        contradiction
                      | succ f =>
                        cases f with
                        | zero =>
                          change none = some (t,some r) at run
                          contradiction
                        | succ f =>
                          cases f with
                          | zero =>
                            change none = some (t,some r) at run
                            contradiction
                          | succ f =>
                            cases f with
                            | zero =>
                              change none = some (t,some r) at run
                              contradiction
                            | succ f =>
                              cases f with
                              | zero =>
                                change none = some (t,some r) at run
                                contradiction
                              | succ f =>
                                cases f with
                                | zero =>
                                  change none = some (t,some r) at run
                                  contradiction
                                | succ f =>
                                  change none = some (t,some r) at run
                                  contradiction

#print axioms refuted
end Project.F_table_put
end Case_unchecked_second

namespace Case_lost_owner
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun _ => true

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  cases f with
                  | zero =>
                    change none = some (t,some r) at run
                    contradiction
                  | succ f =>
                    cases f with
                    | zero =>
                      change none = some (t,some r) at run
                      contradiction
                    | succ f =>
                      cases f with
                      | zero =>
                        change none = some (t,some r) at run
                        contradiction
                      | succ f =>
                        cases f with
                        | zero =>
                          change none = some (t,some r) at run
                          contradiction
                        | succ f =>
                          cases f with
                          | zero =>
                            change none = some (t,some r) at run
                            contradiction
                          | succ f =>
                            cases f with
                            | zero =>
                              change none = some (t,some r) at run
                              contradiction
                            | succ f =>
                              cases f with
                              | zero =>
                                change none = some (t,some r) at run
                                contradiction
                              | succ f =>
                                cases f with
                                | zero =>
                                  change none = some (t,some r) at run
                                  contradiction
                                | succ f =>
                                  change none = some (t,some r) at run
                                  contradiction

#print axioms refuted
end Project.F_table_put
end Case_lost_owner

namespace Case_damaged_rollback
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.lit (0 : Nat)) s).bind (fun i => ((CL.lit (0 : Nat)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (false : Bool))))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun i => decide (i = 0)

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  have spec := ok.2
                  rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_neg (by decide)] at spec
                  have same : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_values.buf.data 0 = 7)
                      (body (f+8) (init specimen decision)) := by
                    rw [run]
                    change t.a.p_t.f_values.buf.data 0 = 7
                    rw [spec.2.1]
                    rfl
                  change 0 = 7 at same
                  contradiction

#print axioms refuted
end Project.F_table_put
end Case_damaged_rollback

namespace Case_missing_value
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun _ => true

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  cases f with
                  | zero =>
                    change none = some (t,some r) at run
                    contradiction
                  | succ f =>
                    cases f with
                    | zero =>
                      change none = some (t,some r) at run
                      contradiction
                    | succ f =>
                      cases f with
                      | zero =>
                        change none = some (t,some r) at run
                        contradiction
                      | succ f =>
                        cases f with
                        | zero =>
                          change none = some (t,some r) at run
                          contradiction
                        | succ f =>
                          cases f with
                          | zero =>
                            change none = some (t,some r) at run
                            contradiction
                          | succ f =>
                            cases f with
                            | zero =>
                              change none = some (t,some r) at run
                              contradiction
                            | succ f =>
                              cases f with
                              | zero =>
                                change none = some (t,some r) at run
                                contradiction
                              | succ f =>
                                cases f with
                                | zero =>
                                  change none = some (t,some r) at run
                                  contradiction
                                | succ f =>
                                  have spec := ok.2
                                  rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_pos (by decide)] at spec
                                  have impossible : CL.Meets (fun (u : State) (_ : Bool) => ¬ Maps u.a.p_t 15 0)
                                      (body (f+16) (init specimen decision)) := by
                                    rw [run]
                                    change ¬ Maps t.a.p_t 15 0
                                    rw [spec.2.1]
                                    rintro (⟨bad, _⟩ | ⟨_, _, j, _, key, val⟩)
                                    · contradiction
                                    by_cases h : j = 0
                                    · simp [specimen, h] at val
                                    · simp [specimen, priorKeys, h] at key
                                      split at key <;> omega
                                  change ¬ Maps _ 15 0 at impossible
                                  exact impossible ⟨by decide, 15, by decide, rfl, rfl⟩

#print axioms refuted
end Project.F_table_put
end Case_missing_value

namespace Case_old_modulus
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.add (CL.get (fun s : State => s.a.p_t.f_used)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun _ => true

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  cases f with
                  | zero =>
                    change none = some (t,some r) at run
                    contradiction
                  | succ f =>
                    cases f with
                    | zero =>
                      change none = some (t,some r) at run
                      contradiction
                    | succ f =>
                      cases f with
                      | zero =>
                        change none = some (t,some r) at run
                        contradiction
                      | succ f =>
                        cases f with
                        | zero =>
                          change none = some (t,some r) at run
                          contradiction
                        | succ f =>
                          cases f with
                          | zero =>
                            change none = some (t,some r) at run
                            contradiction
                          | succ f =>
                            cases f with
                            | zero =>
                              change none = some (t,some r) at run
                              contradiction
                            | succ f =>
                              cases f with
                              | zero =>
                                change none = some (t,some r) at run
                                contradiction
                              | succ f =>
                                cases f with
                                | zero =>
                                  change none = some (t,some r) at run
                                  contradiction
                                | succ f =>
                                  have layout : CL.Meets (fun (u : State) (_ : Bool) =>
                                      u.a.p_t.f_keys.buf.size = 31 ∧ u.a.p_t.f_keys.buf.data 0 = 15 ∧ u.a.p_t.f_keys.buf.data 15 = 0)
                                      (body (f+16) (init specimen decision)) := ⟨rfl,rfl,rfl⟩
                                  rw [run] at layout
                                  change t.a.p_t.f_keys.buf.size = 31 ∧ t.a.p_t.f_keys.buf.data 0 = 15 ∧
                                    t.a.p_t.f_keys.buf.data 15 = 0 at layout
                                  obtain ⟨size,key,empty⟩ := layout
                                  obtain ⟨d,_,pos,prior⟩ := ok.1.2.2.2.2.2 0 (by omega) (by omega)
                                  rw [size,key] at pos prior
                                  cases d with
                                  | zero => contradiction
                                  | succ d => exact (prior 0 (Nat.zero_lt_succ d)).1 empty

#print axioms refuted
end Project.F_table_put
end Case_old_modulus

namespace Case_missing_increment
namespace Project
structure Obj where
  f_keys : CL.Heap
  f_values : CL.Heap
  f_cap : Nat
  f_used : Nat
  cancelled : Nat

def Obj.empty : Obj := ⟨(⟨0, 0, Buf.zero 0, none, false⟩ : Heap), (⟨0, 0, Buf.zero 0, none, false⟩ : Heap), 0, 0, 0⟩
def Obj.valid (o : Obj) : Prop := o.f_keys.ok ∧ o.f_values.ok ∧ o.f_cap ≤ maxWord ∧ o.f_used ≤ maxWord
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

def count (b : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + if b.data n = 0 then 0 else 1

def slot (n k d : Nat) : Nat :=
  if k % n + d < n then k % n + d else k % n + d - n

def Scanned (b : Buf) (k i : Nat) : Prop :=
  ∃ d < b.size, i = slot b.size k d ∧
    ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k

def Stop (b : Buf) (k i : Nat) : Prop :=
  Scanned b k i ∧ (b.data i = 0 ∨ b.data i = k)

def Ordered (b : Buf) : Prop :=
  ∀ i, i < b.size → b.data i ≠ 0 → Scanned b (b.data i) i

def Entry (keys vals : Buf) (n k v : Nat) : Prop :=
  k ≠ 0 ∧ ∃ i, i < n ∧ keys.data i = k ∧ vals.data i = v

def invariant (o : Obj) : Prop :=
  o.f_keys.buf.size = o.f_cap ∧ o.f_values.buf.size = o.f_cap ∧
  o.f_used ≤ o.f_cap / 2 ∧ count o.f_keys.buf o.f_cap = o.f_used ∧ Ordered o.f_keys.buf

theorem initial : invariant Obj.empty := by simp [invariant, Obj.empty, Ordered, count]

def Maps (o : Obj) (k v : Nat) : Prop := Entry o.f_keys.buf o.f_values.buf o.f_cap k v

def Updated (o t : Obj) (k v : Nat) : Prop :=
  ∀ x y, Maps t x y ↔ (x = k ∧ y = v) ∨ (x ≠ k ∧ Maps o x y)

def Missing (o : Obj) (k : Nat) : Prop := ∀ v, ¬ Maps o k v

def NeedsGrowth (o : Obj) (k : Nat) : Prop :=
  Missing o k ∧ o.f_used ≥ o.f_cap / 2

def nextSize (n : Nat) : Nat := if n = 0 then 15 else n * 2 + 1
def rollback (o : Obj) : Obj := {o with cancelled := o.cancelled+1}

namespace F_table_put
open Classical in
def post (a t : Args) (p : Permit) (r : Bool) : Prop :=
  if a.p_k = 0 then r = false ∧ t = a
  else if NeedsGrowth a.p_t a.p_k then
    if a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false then r = false ∧ t = a
    else if p 1 then
      r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧
      t.p_t.f_cap = nextSize a.p_t.f_cap ∧ t.p_t.f_used = a.p_t.f_used + 1 ∧
      t.p_t.issued = a.p_t.issued + 2 ∧ t.p_t.released = a.p_t.issued
    else r = false ∧ t = {a with p_t := rollback a.p_t} ∧
      t.p_t.issued = a.p_t.issued + 1 ∧ t.p_t.released = a.p_t.released + 1
  else r = true ∧ Updated a.p_t t.p_t a.p_k a.p_v ∧ t.p_t.f_cap = a.p_t.f_cap ∧
    t.p_t.f_used = (if Missing a.p_t a.p_k then a.p_t.f_used+1 else a.p_t.f_used) ∧
    t.p_t.issued = a.p_t.issued ∧ t.p_t.released = a.p_t.released
end F_table_put

namespace F_table_get
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  if r then Maps a.p_t a.p_k (t.p_out.data 0) ∧
    t = {a with p_out := a.p_out.put 0 (t.p_out.data 0)}
  else t = a ∧ Missing a.p_t a.p_k
end F_table_get

namespace F_table_destroy
def post (a t : Args) (_ : Permit) (r : Bool) : Prop :=
  r = true ∧ t.p_t.f_cap = 0 ∧ t.p_t.f_used = 0 ∧ t.p_t.issued = a.p_t.issued ∧
    t.p_t.released = a.p_t.issued ∧ ∀ k v, ¬ Maps t.p_t k v
end F_table_destroy

def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]
theorem accounted (o : Obj) (h : Good o) : o.issued = o.released + o.live := by
  obtain ⟨f0, f1, _, _⟩ := h.1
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
  v_j : Nat
  v_h : Nat
  v_p : Bool
  v_q : Bool
def init (a : Args) (permit : Permit) : State := ⟨a, permit, 0, 0, 0, 0, false, false⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))) (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))) CL.skip)
def cond3 : CL.Expr State Bool := (CL.ne (fun (s : State) => if s.v_p then none else ((CL.get (fun s : State => s.v_h)) s).bind (fun i => s.a.p_t.f_keys.freshLoad i)) (CL.lit (0 : Nat)))
def step3 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.add (CL.get (fun s : State => s.v_h)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_h)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.lit (0 : Nat))) CL.skip))
def rest3 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => if s.v_p then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) s).bind (fun x => s.a.p_t.f_keys.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (fun _ (s : State) => if s.v_q then none else (((CL.get (fun s : State => s.v_h)) s).bind (fun i => ((fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_values.load i)) s).bind (fun x => s.a.p_t.f_values.freshStore i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_j)) (CL.get (fun s : State => s.a.p_t.f_cap)))
def step2 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_h := x}) (CL.umod (fun (s : State) => ((CL.get (fun s : State => s.v_j)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.v_n))))
    (CL.seq (CL.loop cond3 step3)
    rest3)) CL.skip)
    (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.add (CL.get (fun s : State => s.v_j)) (CL.lit (1 : Nat)))))
def cond4 : CL.Expr State Bool := (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat)))
def step4 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.v_n))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest2 : CL.Cmd State Bool := (CL.seq (fun _ (s : State) => (s.a.p_t.f_keys.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (s.a.p_t.f_values.free).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.install).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => if s.v_q then none else (s.a.p_t.f_values.install).bind (fun k => some ({s with v_q := true, a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_cap := x}}}) (CL.get (fun s : State => s.v_n)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.v_n))))
    (CL.loop cond4 step4)))))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
    (CL.seq (CL.loop cond1 step1)
    rest1)) CL.skip)
    (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_t.f_used)) (CL.udiv (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat)))) (CL.seq (CL.branch (CL.gt (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (1152921504606846975 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.lit (15 : Nat)))
    (CL.seq (CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat))) (CL.assign (fun (s : State) x => {s with v_n := x}) (CL.add (CL.mul (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (2 : Nat))) (CL.lit (1 : Nat)))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_keys.alloc (s.permit 0) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_p then none else some s.a.p_t.f_keys.tmp.isNone) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_n)) s).bind (fun n => s.a.p_t.f_values.alloc (s.permit 1) n)).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.seq (CL.branch (fun (s : State) => if s.v_q then none else some s.a.p_t.f_values.tmp.isNone) (CL.seq (fun _ (s : State) => if s.v_p then none else (s.a.p_t.f_keys.discard).bind (fun k => some ({s with v_p := true, a := {s.a with p_t := {s.a.p_t with cancelled := s.a.p_t.cancelled + 1, f_keys := k}}}, none)))
    (CL.ret (CL.lit (false : Bool)))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_j := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond2 step2)
    rest2))))))))) CL.skip)
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_k)) s).bind (fun x => s.a.p_t.f_keys.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := k}}}, none)))
    (CL.seq (fun _ (s : State) => (((CL.get (fun s : State => s.v_i)) s).bind (fun i => ((CL.get (fun s : State => s.a.p_v)) s).bind (fun x => s.a.p_t.f_values.store i x))).bind (fun k => some ({s with a := {s.a with p_t := {s.a.p_t with f_values := k}}}, none)))
    (CL.ret (CL.lit (true : Bool)))))))))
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
def cond1 : CL.Expr State Bool := (CL.both (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ne (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.get (fun s : State => s.a.p_k))))
def step1 : CL.Cmd State Bool := (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
    (CL.branch (CL.eq (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_t.f_cap))) (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat))) CL.skip))
def rest1 : CL.Cmd State Bool := (CL.seq (CL.branch (CL.eq (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_keys.load i)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (fun (s : State) => ((CL.get (fun s : State => s.v_i)) s).bind (fun i => s.a.p_t.f_values.load i)))
    (CL.ret (CL.lit (true : Bool)))))
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.either (CL.eq (CL.get (fun s : State => s.a.p_k)) (CL.lit (0 : Nat))) (CL.eq (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit (0 : Nat)))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.umod (CL.get (fun s : State => s.a.p_k)) (CL.get (fun s : State => s.a.p_t.f_cap))))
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
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool)))))))))
def Claim : Prop := ∀ (a : Args) (permit : Permit), valid a →
  CL.Total body (init a permit) (fun t r =>
    Good t.a.p_t ∧ post a t.a permit r ∧ Drained t.a.p_t)
end F_table_destroy


end Project

namespace Project.F_table_put
def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)

def decision : Permit := fun _ => true

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
  cases f with
  | zero =>
    change none = some (t,some r) at run
    contradiction
  | succ f =>
    cases f with
    | zero =>
      change none = some (t,some r) at run
      contradiction
    | succ f =>
      cases f with
      | zero =>
        change none = some (t,some r) at run
        contradiction
      | succ f =>
        cases f with
        | zero =>
          change none = some (t,some r) at run
          contradiction
        | succ f =>
          cases f with
          | zero =>
            change none = some (t,some r) at run
            contradiction
          | succ f =>
            cases f with
            | zero =>
              change none = some (t,some r) at run
              contradiction
            | succ f =>
              cases f with
              | zero =>
                change none = some (t,some r) at run
                contradiction
              | succ f =>
                cases f with
                | zero =>
                  change none = some (t,some r) at run
                  contradiction
                | succ f =>
                  cases f with
                  | zero =>
                    change none = some (t,some r) at run
                    contradiction
                  | succ f =>
                    cases f with
                    | zero =>
                      change none = some (t,some r) at run
                      contradiction
                    | succ f =>
                      cases f with
                      | zero =>
                        change none = some (t,some r) at run
                        contradiction
                      | succ f =>
                        cases f with
                        | zero =>
                          change none = some (t,some r) at run
                          contradiction
                        | succ f =>
                          cases f with
                          | zero =>
                            change none = some (t,some r) at run
                            contradiction
                          | succ f =>
                            cases f with
                            | zero =>
                              change none = some (t,some r) at run
                              contradiction
                            | succ f =>
                              cases f with
                              | zero =>
                                change none = some (t,some r) at run
                                contradiction
                              | succ f =>
                                cases f with
                                | zero =>
                                  change none = some (t,some r) at run
                                  contradiction
                                | succ f =>
                                  have spec := ok.2
                                  rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_pos (by decide)] at spec
                                  have num : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_used = 8)
                                      (body (f+16) (init specimen decision)) := by
                                    rw [run]
                                    exact spec.2.2.2.1
                                  change 7 = 8 at num
                                  contradiction

#print axioms refuted
end Project.F_table_put
end Case_missing_increment
