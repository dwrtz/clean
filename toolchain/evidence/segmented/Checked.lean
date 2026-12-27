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

-- Circular addresses cover the table exactly once in its first size steps.
theorem slot_lt {n k d : Nat} (hd : d < n) : slot n k d < n := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot
  split <;> omega

theorem slot_inj {n k d e : Nat} (hd : d < n) (he : e < n)
    (same : slot n k d = slot n k e) : d = e := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot at same
  split at same <;> split at same <;> omega

theorem slot_onto {n k j : Nat} (hj : j < n) : ∃ d < n, slot n k d = j := by
  have := Nat.mod_lt k (by omega : 0 < n)
  by_cases h : k % n ≤ j
  · refine ⟨j - k%n, by omega, ?_⟩
    unfold slot
    split <;> omega
  · refine ⟨n - k%n + j, by omega, ?_⟩
    unfold slot
    split <;> omega

theorem slot_next {n k d : Nat} (hd : d+1 < n) :
    slot n k (d+1) = if slot n k d + 1 = n then 0 else slot n k d + 1 := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot
  split <;> split <;> split <;> omega

-- The size of an occupied prefix counts only nonzero keys.
theorem count_le (b : Buf) (n : Nat) : count b n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [count]
    split <;> omega

theorem count_zero (n m : Nat) : count (Buf.zero n) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [count, ih]

theorem ordered_zero (n : Nat) : Ordered (Buf.zero n) := by simp [Ordered, Buf.zero]

theorem count_mono (b : Buf) {n m : Nat} (le : n ≤ m) : count b n ≤ count b m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    exact hn ▸ Nat.le_refl _
  | succ m ih =>
    by_cases h : n = m+1
    · exact h ▸ Nat.le_refl _
    · rw [count]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem count_same_prefix (b : Buf) (i k n : Nat) (hi : n ≤ i) :
    count (b.put i k) n = count b n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [count, count, Buf.put_other _ _ _ _ (by omega), ih (by omega)]

theorem count_put {b : Buf} {i k n : Nat} (hi : i < n) (hk : k ≠ 0) :
    count (b.put i k) n = count b n + (if b.data i = 0 then 1 else 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [count, count]
    by_cases h : i = m
    · subst m
      rw [count_same_prefix _ _ _ _ (Nat.le_refl i), Buf.put_same, if_neg hk]
      split <;> omega
    · rw [Buf.put_other _ _ _ _ (Ne.symm h), ih (by omega)]
      omega

private theorem full_prefix (b : Buf) (n : Nat) (full : ∀ i, i < n → b.data i ≠ 0) :
    count b n = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [count, if_neg (full m (by omega)), ih (fun i hi => full i (by omega))]

-- A vacant position has a distance on the circular path. An earlier
-- matching key or vacancy takes priority over that particular witness.
theorem exists_stop {b : Buf} (k : Nat) (space : count b b.size < b.size) :
    ∃ i, Stop b k i := by
  have hole : ∃ i < b.size, b.data i = 0 := by
    apply Classical.byContradiction
    intro no
    have full := full_prefix b b.size (fun i hi h => no ⟨i,hi,h⟩)
    omega
  obtain ⟨i,hi,hole⟩ := hole
  obtain ⟨d,hd,eq⟩ := slot_onto (k := k) hi
  have forward : ∀ n, n ≤ d →
      (∃ i, Stop b k i) ∨
      (∀ e, e ≤ n → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k) := by
    intro n hn
    induction n with
    | zero =>
      by_cases h : b.data (slot b.size k 0) = 0 ∨ b.data (slot b.size k 0) = k
      · exact Or.inl ⟨_,⟨0,by omega,rfl,fun e he => by omega⟩,h⟩
      · right
        intro e he
        have : e = 0 := by omega
        subst e
        exact ⟨fun h0 => h (.inl h0),fun h1 => h (.inr h1)⟩
    | succ n ih =>
      rcases ih (by omega) with found | checked
      · exact .inl found
      by_cases h : b.data (slot b.size k (n+1)) = 0 ∨ b.data (slot b.size k (n+1)) = k
      · exact Or.inl ⟨_,⟨n+1,by omega,rfl,fun e he => checked e (by omega)⟩,h⟩
      · right
        intro e he
        by_cases earlier : e ≤ n
        · exact checked e earlier
        have : e = n + 1 := by omega
        subst e
        exact ⟨fun h0 => h (.inl h0),fun h1 => h (.inr h1)⟩
  rcases forward d (Nat.le_refl d) with found | checked
  · exact found
  · exact False.elim ((checked d (Nat.le_refl d)).1 (by rwa [eq]))

theorem stop_lt {b : Buf} {k i : Nat} (hs : Stop b k i) : i < b.size := by
  obtain ⟨d,hd,rfl,_⟩ := hs.1
  exact slot_lt hd

theorem stop_unique {b : Buf} {k i j : Nat} (hs : Stop b k i) (ht : Stop b k j) :
    i = j := by
  obtain ⟨⟨d,_,rfl,priorD⟩,atD⟩ := hs
  obtain ⟨⟨e,_,rfl,priorE⟩,atE⟩ := ht
  rcases Nat.lt_trichotomy d e with lt | eq | gt
  · exact False.elim (atD.elim (priorE d lt).1 (priorE d lt).2)
  · rw [eq]
  · exact False.elim (atE.elim (priorD e gt).1 (priorD e gt).2)

theorem stop_key {b : Buf} {k i j : Nat} (ord : Ordered b) (hk : k ≠ 0)
    (hs : Stop b k i) (hj : j < b.size) (key : b.data j = k) : j = i := by
  have scanned := ord j hj (by rwa [key])
  rw [key] at scanned
  exact stop_unique ⟨scanned,Or.inr key⟩ hs

theorem key_unique {b : Buf} {i j : Nat} (ord : Ordered b) (hi : i < b.size)
    (hj : j < b.size) (nz : b.data i ≠ 0) (same : b.data i = b.data j) : i = j :=
  (stop_key ord nz ⟨ord i hi nz,Or.inr rfl⟩ hj same.symm).symm

-- No insertion can hide a different key behind a vacancy. A key's own
-- path cannot revisit its destination before reaching it.
theorem ordered_put {b : Buf} {k i : Nat} (ord : Ordered b) (hk : k ≠ 0)
    (hs : Stop b k i) : Ordered (b.put i k) := by
  intro j hj nz
  by_cases eq : j = i
  · subst j
    rw [Buf.put_same]
    obtain ⟨d,hd,atD,prior⟩ := hs.1
    refine ⟨d,hd,atD,?_⟩
    intro e he
    have other : slot b.size k e ≠ i := by
      intro same
      have := slot_inj (by omega) hd (same.trans atD)
      omega
    rw [Buf.put_size, Buf.put_other _ _ _ _ other]
    exact prior e he
  · rw [Buf.put_other _ _ _ _ eq] at nz ⊢
    obtain ⟨d,hd,atD,prior⟩ := ord j hj nz
    refine ⟨d,hd,atD,?_⟩
    intro e he
    rw [Buf.put_size]
    by_cases touches : slot b.size (b.data j) e = i
    · rw [touches, Buf.put_same]
      exact ⟨hk,fun same => eq (stop_key ord hk hs hj same.symm)⟩
    · rw [Buf.put_other _ _ _ _ touches]
      exact prior e he

theorem entry_put {b c : Buf} {k i : Nat} (v x y : Nat) (ord : Ordered b)
    (hk : k ≠ 0) (hs : Stop b k i) :
    Entry (b.put i k) (c.put i v) b.size x y ↔
    (x = k ∧ y = v) ∨ (x ≠ k ∧ Entry b c b.size x y) := by
  constructor
  · rintro ⟨nz,j,hj,key,val⟩
    by_cases eq : j = i
    · subst j
      rw [Buf.put_same] at key val
      exact Or.inl ⟨key.symm,val.symm⟩
    · rw [Buf.put_other _ _ _ _ eq] at key val
      exact Or.inr ⟨fun same => eq (stop_key ord hk hs hj (key.trans same)), nz,j,hj,key,val⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ne,nz,j,hj,key,val⟩)
    · exact ⟨hk,i,stop_lt hs,Buf.put_same _ _ _,Buf.put_same _ _ _⟩
    · have other : j ≠ i := by
        intro eq
        subst j
        exact hs.2.elim (fun empty => nz (key.symm.trans empty))
          (fun matchK => ne (key.symm.trans matchK))
      exact ⟨nz,j,hj,(Buf.put_other _ _ _ _ other).trans key,
                      (Buf.put_other _ _ _ _ other).trans val⟩
-- A concrete bound on guard evaluations applies to all four probe loops.
theorem probe_run {S : Type} {b : Buf} {k i : Nat} (hs : Stop b k i)
    (st : Nat → S) (c : CL.Expr S Bool) (step : CL.Cmd S Bool)
    (guard : ∀ j, j < b.size → c (st j) = some (decide (b.data j ≠ 0 ∧ b.data j ≠ k)))
    (move : ∀ j, j < b.size → ∀ f,
      step f (st j) = some (st (if j+1 = b.size then 0 else j+1),none))
    (fuel : Nat) (enough : b.size ≤ fuel) :
    CL.loop c step fuel (st (k % b.size)) = some (st i,none) := by
  obtain ⟨⟨d,hd,eq,before⟩,last⟩ := hs
  have run (f e : Nat) (le : e ≤ d) (room : d-e < f) :
      CL.loop c step f (st (slot b.size k e)) = some (st i,none) := by
    induction f generalizing e with
    | zero => omega
    | succ f ih =>
      have valid : slot b.size k e < b.size := slot_lt (by omega)
      rw [CL.loop, guard _ valid]
      by_cases done : e = d
      · subst e
        rw [← eq]
        rcases last with h|h <;> simp [h]
      · have take := before e (by omega)
        have next := ih (e+1) (by omega) (by omega)
        rw [slot_next (by omega : e+1 < b.size)] at next
        simpa [take.1,take.2,move _ valid] using next
  have start : slot b.size k 0 = k % b.size := by
    simp [slot, Nat.mod_lt k (by omega : 0 < b.size)]
  simpa only [start] using run fuel 0 (by omega) (by omega)

theorem space {o : Obj} (ho : Good o) (positive : o.f_cap ≠ 0) :
    count o.f_keys.buf o.f_keys.buf.size < o.f_keys.buf.size := by
  rw [ho.2.1,ho.2.2.2.2.1]
  have := ho.2.2.2.1
  omega

theorem absent {o : Obj} {k i : Nat} (ho : Good o) (hk : k ≠ 0)
    (hs : Stop o.f_keys.buf k i) (zero : o.f_keys.buf.data i = 0) : Missing o k := by
  rintro v ⟨_,j,hj,key,_⟩
  have eq := stop_key ho.2.2.2.2.2 hk hs (Nat.lt_of_lt_of_eq hj ho.2.1.symm) key
  subst j
  exact hk (key.symm.trans zero)

theorem missing_at {o : Obj} {k : Nat} (ho : Good o) (hk : k ≠ 0) (missing : Missing o k)
    (j : Nat) (hj : j < o.f_keys.buf.size) : o.f_keys.buf.data j ≠ k := by
  intro eq
  exact missing _ ⟨hk,j,Nat.lt_of_lt_of_eq hj ho.2.1,eq,rfl⟩

theorem maps_unique {o : Obj} (ho : Good o) {k x y : Nat}
    (hx : Maps o k x) (hy : Maps o k y) : x = y := by
  obtain ⟨hk,i,hi,ki,vi⟩ := hx
  obtain ⟨_,j,hj,kj,vj⟩ := hy
  have eq := key_unique ho.2.2.2.2.2 (Nat.lt_of_lt_of_eq hi ho.2.1.symm) (Nat.lt_of_lt_of_eq hj ho.2.1.symm)
    (ki ▸ hk) (ki.trans kj.symm)
  subst j
  exact vi.symm.trans vj
namespace F_table_put
theorem search (a : Args) (p : Permit) (hv : valid a) (nz : a.p_t.f_cap ≠ 0)
    (fuel : Nat) (enough : a.p_t.f_cap ≤ fuel) :
    ∃ i, Stop a.p_t.f_keys.buf a.p_k i ∧
      CL.loop cond1 step1 fuel {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some ({init a p with v_i := i}, none) := by
  obtain ⟨i,hs⟩ := exists_stop a.p_k (space hv.1 nz)
  have sz := hv.1.2.1
  refine ⟨i,hs,?_⟩
  rw [← sz]
  apply probe_run hs (fun j => {init a p with v_i := j}) cond1 step1
  · intro j hj
    have read := Heap.load_live hv.1.1.1.1.1 hj
    by_cases z : a.p_t.f_keys.buf.data j = 0 <;>
      simp [cond1, init, CL.both, CL.ne, CL.get, CL.lit, read, z]
  · intro j hj f
    have room : j+1 ≤ maxWord := Nat.le_trans hj (sz.symm ▸ hv.1.1.2.2.1)
    rw [sz]
    by_cases wrap : j + 1 = a.p_t.f_cap <;>
      simp [step1, CL.seq, CL.assign, CL.add, CL.branch, CL.eq, CL.get, CL.lit, CL.skip, init, hv.1.1.2.2.1, room, wrap]
  · rwa [sz]
end F_table_put

namespace F_table_get
theorem search (a : Args) (p : Permit) (hv : valid a) (nz : a.p_t.f_cap ≠ 0)
    (fuel : Nat) (enough : a.p_t.f_cap ≤ fuel) :
    ∃ i, Stop a.p_t.f_keys.buf a.p_k i ∧
      CL.loop cond1 step1 fuel {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some ({init a p with v_i := i}, none) := by
  obtain ⟨i,hs⟩ := exists_stop a.p_k (space hv.1 nz)
  have sz := hv.1.2.1
  refine ⟨i,hs,?_⟩
  rw [← sz]
  apply probe_run hs (fun j => {init a p with v_i := j}) cond1 step1
  · intro j hj
    have read := Heap.load_live hv.1.1.1.1.1 hj
    by_cases z : a.p_t.f_keys.buf.data j = 0 <;>
      simp [cond1, init, CL.both, CL.ne, CL.get, CL.lit, read, z]
  · intro j hj f
    have room : j+1 ≤ maxWord := Nat.le_trans hj (sz.symm ▸ hv.1.1.2.2.1)
    rw [sz]
    by_cases wrap : j + 1 = a.p_t.f_cap <;>
      simp [step1, CL.seq, CL.assign, CL.add, CL.branch, CL.eq, CL.get, CL.lit, CL.skip, init, hv.1.1.2.2.1, room, wrap]
  · rwa [sz]
end F_table_get

namespace F_table_get
theorem proved : Claim := by
  intro a p hv
  by_cases early : a.p_k = 0 ∨ a.p_t.f_cap = 0
  · refine ⟨0, init a p, false,?_,hv.1,rfl,?_⟩
    · rcases early with h|h <;>
        simp [body, CL.seq, CL.branch, CL.either, CL.eq, CL.get, CL.lit, CL.ret, init, h]
    · rintro _ ⟨nz, j, hj, _⟩
      omega
  obtain ⟨hk,nz⟩ := not_or.mp early
  obtain ⟨i,hs,loop⟩ := search a p hv nz a.p_t.f_cap (by omega)
  let here := {init a p with v_i := i}
  have before (t : State) (r : Bool) (run : rest1 a.p_t.f_cap here = some (t,some r)) :
      body a.p_t.f_cap (init a p) = some (t,some r) := by
    have first : (CL.loop cond1 step1) a.p_t.f_cap {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some (here, none) := loop
    simp only [body]
    rw [CL.seq_continue (t := init a p), CL.seq_continue (t := {init a p with v_i := a.p_k % a.p_t.f_cap}),
      CL.seq_continue first, run]
    · simp [CL.assign,CL.umod,CL.get,init,nz]
    · simp [CL.branch,CL.either,CL.eq,CL.get,CL.lit,CL.skip,init,nz,hk]
  have hi := stop_lt hs
  have readK := Heap.load_live hv.1.1.1.1.1 hi
  have lt := Nat.lt_of_lt_of_eq hi hv.1.2.1
  by_cases empty : a.p_t.f_keys.buf.data i = 0
  · refine ⟨a.p_t.f_cap,here,false,before _ _ ?_,hv.1,rfl,absent hv.1 hk hs empty⟩
    simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,empty,readK]
  have readV := Heap.load_live hv.1.1.2.1.1.1 (Nat.lt_of_lt_of_eq lt hv.1.2.2.1.symm)
  let v := a.p_t.f_values.buf.data i
  refine ⟨a.p_t.f_cap,{here with a := {a with p_out := a.p_out.put 0 v}},true,
    before _ _ ?_,hv.1,?_⟩
  · simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.store,CL.skip,CL.ret,
      empty,readK,readV,hv.2.2.2,v]
  · simp only [post, if_true, Buf.put_same]
    exact ⟨⟨hk,i,lt,hs.2.resolve_left empty,rfl⟩,trivial⟩
end F_table_get
namespace F_table_put

-- The two old owners remain live while their new arrays are being filled.
def staged (a : Args) (p : Permit) (i n j h : Nat) (x y : Buf) : State :=
  let o := a.p_t
  let l := {o.f_keys with issued := o.f_keys.issued + 1, tmp := some x}
  let r := {o.f_values with issued := o.f_values.issued + 1, tmp := some y}
  ⟨{a with p_t := {o with f_keys := l, f_values := r}},p,i,n,j,h,false,false⟩

-- After j old slots exactly the entries of the old prefix have migrated.
private def Moved (o : Obj) (n j : Nat) (x y : Buf) : Prop :=
  x.size = n ∧ y.size = n ∧ x.ok ∧ y.ok ∧ Ordered x ∧
  count x n = count o.f_keys.buf j ∧
  ∀ k v, Entry x y n k v ↔ Entry o.f_keys.buf o.f_values.buf j k v

private theorem moved_skip {o : Obj} {n j : Nat} {x y : Buf} (m : Moved o n j x y)
    (vacant : o.f_keys.buf.data j = 0) : Moved o n (j+1) x y := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := m
  refine ⟨sx,sy,ox,oy,ord, by simp [count, vacant, num], ?_⟩
  intro k v
  rw [pairs]
  constructor
  · rintro ⟨hk,t,lt,key,val⟩
    exact ⟨hk,t,by omega,key,val⟩
  · rintro ⟨hk,t,lt,key,val⟩
    have ne : t ≠ j := by intro h; subst t; exact hk (key.symm.trans vacant)
    exact ⟨hk,t,by omega,key,val⟩

-- An occupied old slot has not occurred earlier since the old keys are unique.
private theorem next_absent {o : Obj} {n j : Nat} {x y : Buf} (m : Moved o n j x y)
    (ord : Ordered o.f_keys.buf) (hj : j < o.f_keys.buf.size) (nz : o.f_keys.buf.data j ≠ 0)
    (v : Nat) : ¬ Entry x y n (o.f_keys.buf.data j) v := by
  intro hit
  obtain ⟨_,t,lt,key,_⟩ := (m.2.2.2.2.2.2 _ v).mp hit
  exact (Nat.ne_of_lt lt) (key_unique ord hj (by omega) nz key.symm).symm

private theorem moved_add {o : Obj} {n j h : Nat} {x y : Buf} (m : Moved o n j x y)
    (kw : o.f_keys.buf.data j ≤ maxWord) (vw : o.f_values.buf.data j ≤ maxWord)
    (nz : o.f_keys.buf.data j ≠ 0) (stop : Stop x (o.f_keys.buf.data j) h)
    (empty : x.data h = 0) (absent : ∀ v, ¬ Entry x y n (o.f_keys.buf.data j) v) :
    Moved o n (j+1) (x.put h (o.f_keys.buf.data j)) (y.put h (o.f_values.buf.data j)) := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := m
  subst n
  refine ⟨rfl,sy,Buf.ok_put ox _ kw,Buf.ok_put oy _ vw,ordered_put ord nz stop,?_,?_⟩
  · rw [count_put (stop_lt stop) nz, num]
    simp [count,empty,nz]
  intro k v
  rw [entry_put _ _ _ ord nz stop]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,old⟩)
    · exact ⟨nz,j,Nat.lt_succ_self _,rfl,rfl⟩
    obtain ⟨nk,t,lt,key,val⟩ := (pairs k v).mp old
    exact ⟨nk,t,by omega,key,val⟩
  · rintro ⟨nk,t,lt,key,val⟩
    by_cases h : t = j
    · subst t
      exact Or.inl ⟨key.symm,val.symm⟩
    have old := (pairs k v).mpr ⟨nk,t,by omega,key,val⟩
    exact Or.inr ⟨fun e => absent v (e ▸ old),old⟩

-- During migration a search for an old key is a search for a vacant slot.
private theorem fresh_probe (a : Args) (p : Permit) (i n j fuel : Nat)
    {x y : Buf} (sx : x.size = n) (bytes : n ≤ maxWord / 8) (fuelOk : n ≤ fuel)
    (space : count x n < n) (k : Nat) (nz : k ≠ 0)
    (absent : ∀ v, ¬ Entry x y n k v) :
    ∃ h, CL.loop cond3 step3 fuel (staged a p i n j (k % n) x y) =
      some (staged a p i n j h x y, none) ∧ Stop x k h ∧ x.data h = 0 := by
  have ne : ∀ z, z < x.size → x.data z ≠ k := by
    intro z hz eq
    exact absent (y.data z) ⟨nz,z,by omega,eq,rfl⟩
  obtain ⟨h,hs⟩ := exists_stop k (by rw [sx]; exact space : count x x.size < x.size)
  refine ⟨h,?_,hs,hs.2.resolve_right (ne h (stop_lt hs))⟩
  subst n
  refine probe_run hs (fun h => staged a p i x.size j h x y) cond3 step3 ?_ ?_ fuel fuelOk
  · intro z hz
    simp [cond3,CL.ne,CL.get,CL.lit,staged,Heap.freshLoad,hz,ne z hz]
  · intro z hz f
    have inc : z + 1 ≤ maxWord := by unfold maxWord at *; omega
    have fits : x.size ≤ maxWord := by unfold maxWord at *; omega
    by_cases wrap : z + 1 = x.size <;>
      simp [step3,CL.seq,CL.assign,CL.branch,CL.eq,CL.add,CL.get,CL.lit,CL.skip,
        staged,inc,wrap,fits]

-- Both stores address the same new slot and read the same old slot.
private theorem fresh_writes (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (hj : j < a.p_t.f_cap) (hx : h < x.size) (hy : h < y.size) :
    rest3 fuel (staged a p i n j h x y) =
      some (staged a p i n j h (x.put h (a.p_t.f_keys.buf.data j))
        (y.put h (a.p_t.f_values.buf.data j)),none) := by
  obtain ⟨ka,va,_⟩ := hv.1.1
  obtain ⟨sk,sv,_⟩ := hv.1.2
  simp [rest3, CL.seq, CL.get, staged, Heap.load, ka.1.1, va.1.1, sk, sv, hj,
    Heap.freshStore, hx, hy]

private theorem migrate_one (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hj : j < a.p_t.f_cap) (m : Moved a.p_t n j x y) (enough : n ≤ fuel) :
    ∃ l u w, step2 fuel (staged a p i n j h x y) =
        some (staged a p i n (j+1) l u w, none) ∧ Moved a.p_t n (j+1) u w := by
  obtain ⟨ka,va,cap,_⟩ := hv.1.1
  obtain ⟨sk,sv,_,_,old⟩ := hv.1.2
  have next : j + 1 ≤ maxWord := by omega
  by_cases nz : a.p_t.f_keys.buf.data j = 0
  · refine ⟨h,x,y,?_,moved_skip m nz⟩
    simp [step2,CL.seq,CL.branch,CL.ne,CL.get,CL.lit,CL.skip,CL.assign,CL.add,
      staged,Heap.load,ka.1.1,sk,hj,nz,next]
  have ki : j < a.p_t.f_keys.buf.size := by omega
  have vi : j < a.p_t.f_values.buf.size := by omega
  have absent := next_absent m old ki nz
  have room : count x n < n := by
    rw [m.2.2.2.2.2.1]
    exact Nat.lt_of_le_of_lt (count_le _ _) (by omega)
  obtain ⟨l,run,stop,empty⟩ := fresh_probe a p i n j fuel m.1 bytes enough room _ nz absent
  have lx := stop_lt stop
  have ly : l < y.size := by rw [m.2.1,←m.1]; exact lx
  have write := fresh_writes a p i n j l fuel x y hv hj lx ly
  refine ⟨l,_,_,?_,moved_add m (ka.2.2 _ ki) (va.2.2 _ vi) nz stop empty absent⟩
  have pos : n ≠ 0 := by omega
  simp only [staged, ka.1.1] at run write
  simp [step2,CL.seq,CL.branch,CL.ne,CL.get,CL.lit,CL.assign,CL.add,CL.umod,
    staged,Heap.load,ka.1.1,sk,hj,nz,next,pos,run,write]

-- Reserve n guard evaluations for each inner probe. Only outer steps
-- consume fuel as the source index advances from j to the old capacity.
private theorem migrate_rest (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hj : j ≤ a.p_t.f_cap) (m : Moved a.p_t n j x y)
    (enough : a.p_t.f_cap - j + n + 1 < fuel) :
    ∃ l u w, CL.loop cond2 step2 fuel (staged a p i n j h x y) =
      some (staged a p i n a.p_t.f_cap l u w, none) ∧ Moved a.p_t n a.p_t.f_cap u w := by
  induction fuel generalizing j h x y with
  | zero => omega
  | succ f ih =>
    have test : cond2 (staged a p i n j h x y) = some (decide (j < a.p_t.f_cap)) := rfl
    by_cases take : j < a.p_t.f_cap
    · obtain ⟨l,u,w,step,moved⟩ := migrate_one a p i n j h f x y hv large bytes take m (by omega)
      obtain ⟨last,r,s,tail,final⟩ := ih (j+1) l u w (by omega) moved (by omega)
      refine ⟨last,r,s,?_,final⟩
      rw [CL.loop,test]
      simp [take,step,tail]
    · have done : j = a.p_t.f_cap := by omega
      subst j
      refine ⟨h,x,y,?_,m⟩
      rw [CL.loop,test]
      simp

theorem rehash (a : Args) (p : Permit) (i n fuel : Nat) (hv : valid a)
    (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hf : a.p_t.f_cap + n + 1 < fuel) :
    ∃ h x y, CL.loop cond2 step2 fuel (staged a p i n 0 0 (Buf.zero n) (Buf.zero n)) =
      some (staged a p i n a.p_t.f_cap h x y, none) ∧
      x.size = n ∧ y.size = n ∧ x.ok ∧ y.ok ∧ Ordered x ∧ count x n = a.p_t.f_used ∧
      ∀ k v, Entry x y n k v ↔ Maps a.p_t k v := by
  have start : Moved a.p_t n 0 (Buf.zero n) (Buf.zero n) := by
    refine ⟨rfl,rfl,Buf.zero_ok bytes,Buf.zero_ok bytes,ordered_zero n,count_zero n n,?_⟩
    intro k v
    simp [Entry]
    omega
  obtain ⟨h,x,y,run,sx,sy,ox,oy,ord,num,pairs⟩ :=
    migrate_rest a p i n 0 0 fuel _ _ hv large bytes (Nat.zero_le _) start hf
  exact ⟨h,x,y,run,sx,sy,ox,oy,ord,num.trans hv.1.2.2.2.2.1,pairs⟩

end F_table_put
namespace F_table_put

def changed (h : Heap) (i z : Nat) : Heap := {h with buf := h.buf.put i z}
def wrote (o : Obj) (i k v : Nat) : Obj :=
  ⟨changed o.f_keys i k, changed o.f_values i v, o.f_cap,
   o.f_used + (if o.f_keys.buf.data i = 0 then 1 else 0), o.cancelled⟩

theorem written {o : Obj} {k i v : Nat} (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (hs : Stop o.f_keys.buf k i)
    (room : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap / 2) :
    Good (wrote o i k v) ∧ Updated o (wrote o i k v) k v := by
  obtain ⟨kl,vl,cap,_⟩ := ho.1
  obtain ⟨ks,vs,limit,num,ord⟩ := ho.2
  have hi := Nat.lt_of_lt_of_eq (stop_lt hs) ks
  have next : (wrote o i k v).f_used ≤ o.f_cap/2 := by
    simp only [wrote]
    split <;> grind
  refine ⟨⟨⟨⟨kl.1,Buf.ok_put kl.2 i kw⟩,⟨vl.1,Buf.ok_put vl.2 i vw⟩,cap,?_⟩,
    ks,vs,next,?_,ordered_put ord hk hs⟩,?_⟩
  · exact Nat.le_trans next (by omega)
  · simp only [wrote,changed,count_put hi hk,num]
  · intro x y
    have e := entry_put (c := o.f_values.buf) v x y ord hk hs
    rw [ks] at e
    exact e

theorem overwrite {o : Obj} {k i v : Nat} (key : o.f_keys.buf.data i = k) (hk : k ≠ 0) :
    wrote o i k v = {o with f_values := changed o.f_values i v} := by
  have same : o.f_keys.buf.put i k = o.f_keys.buf := by
    unfold Buf.put
    congr
    funext j
    by_cases h : j = i <;> simp [h,key]
  simp [wrote,changed,key,hk,same]

def install (old : Heap) (fresh : Buf) : Heap :=
  ⟨old.issued + 1,old.issued,fresh,none,false⟩

def replaced (o : Obj) (n : Nat) (x y : Buf) : Obj :=
  ⟨install o.f_keys x,install o.f_values y,n,o.f_used,o.cancelled⟩

-- The four loops in the source share one execution budget.
theorem commit (a : Args) (p : Permit) (i n h f : Nat) (x y : Buf)
    (hv : valid a) (hk : a.p_k ≠ 0) (missing : Missing a.p_t a.p_k)
    (hf : n ≤ f) (bytes : n ≤ maxWord / 8) (room : a.p_t.f_used < n/2)
    (sx : x.size = n) (sy : y.size = n) (ox : x.ok) (oy : y.ok)
    (ord : Ordered x) (num : count x n = a.p_t.f_used)
    (pairs : ∀ k v, Entry x y n k v ↔ Maps a.p_t k v) :
    let m := replaced a.p_t n x y
    ∃ z, rest2 f (staged a p i n a.p_t.f_cap h x y) =
      some (⟨{a with p_t := m},p,z,n,a.p_t.f_cap,h,true,true⟩,none) ∧
      Good m ∧ Stop x a.p_k z ∧ x.data z = 0 := by
  let m := replaced a.p_t n x y
  have npos : 0 < n := by omega
  have bound : n ≤ maxWord := by omega
  have good : Good m :=
    ⟨⟨Heap.installed_ok _ ox (by omega),Heap.installed_ok _ oy (by omega),bound,hv.1.1.2.2.2⟩,
      sx,sy,by exact Nat.le_of_lt room,num,ord⟩
  have ne (j : Nat) (hj : j < x.size) : x.data j ≠ a.p_k := by
    intro eq
    exact missing _ ((pairs a.p_k (y.data j)).mp ⟨hk,j,by omega,eq,rfl⟩)
  obtain ⟨z,stop⟩ := exists_stop a.p_k (b := x) (by rw [sx,num]; omega)
  let st := fun j => (⟨{a with p_t := m},p,j,n,a.p_t.f_cap,h,true,true⟩ : State)
  have loop : CL.loop cond4 step4 f (st (a.p_k % n)) = some (st z,none) := by
    rw [← sx]
    apply probe_run stop st cond4 step4
    · intro j hj
      have read := Heap.load_live good.1.1.1.1 hj
      simp [cond4,st,CL.ne,CL.get,CL.lit,read,show m.f_keys.buf = x from rfl,ne j hj]
    · intro j hj budget
      have add : j+1 ≤ maxWord := by omega
      rw [sx]
      by_cases wrap : j+1 = n <;>
        simp [st,step4,CL.seq,CL.branch,CL.assign,CL.get,CL.lit,CL.add,CL.eq,CL.skip,add,wrap,bound]
    · omega
  refine ⟨z,?_,good,stop,stop.2.resolve_right (ne z (stop_lt stop))⟩
  obtain ⟨ka,va,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  have run : rest2 f (staged a p i n a.p_t.f_cap h x y) = CL.loop cond4 step4 f (st (a.p_k % n)) := by
    by_cases zero : a.p_t.f_cap = 0 <;>
      simp [rest2,staged,CL.seq,CL.branch,CL.assign,CL.get,CL.lit,CL.umod,
        Heap.free, Heap.install, ka.1.1, va.1.1, ks, vs, zero, ka.1.count, va.1.count,
        Nat.ne_of_gt npos,st,m,replaced,install]
  exact run.trans loop

end F_table_put
namespace F_table_put
-- Names for two short pieces of body. The final proof uses definitional
-- equality to check their exact correspondence to the generated commands.
def inspect : CL.Cmd State Bool :=
  CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit 0))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x})
      (CL.umod (CL.get (fun s => s.a.p_k)) (CL.get (fun s => s.a.p_t.f_cap))))
      (CL.seq (CL.loop cond1 step1) rest1)) CL.skip

def place : CL.Cmd State Bool :=
  CL.seq (fun _ s => (s.a.p_t.f_keys.store s.v_i s.a.p_k).bind fun h =>
          some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := h}}}, none))
    (CL.seq (fun _ s => (s.a.p_t.f_values.store s.v_i s.a.p_v).bind fun h =>
          some ({s with a := {s.a with p_t := {s.a.p_t with f_values := h}}}, none))
      (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}})
        (CL.add (CL.get (fun s => s.a.p_t.f_used)) (CL.lit 1))) (CL.ret (CL.lit true))))

theorem place_run (s : State) (f : Nat) (ok : Good s.a.p_t)
    (stop : Stop s.a.p_t.f_keys.buf s.a.p_k s.v_i)
    (zero : s.a.p_t.f_keys.buf.data s.v_i = 0) :
    place f s = some ({s with a := {s.a with p_t := wrote s.a.p_t s.v_i s.a.p_k s.a.p_v}}, some true) := by
  obtain ⟨ks,vs,small,_⟩ := ok.2
  have lt := Nat.lt_of_lt_of_eq (stop_lt stop) ks
  have enough : s.a.p_t.f_used + 1 ≤ maxWord := by
    have := ok.1.2.2.1
    omega
  simp [place, CL.seq, CL.assign, CL.add, CL.get, CL.lit, CL.ret, Heap.store, ok.1.1.1.1,
    ok.1.2.1.1.1, ks, vs, lt, enough, wrote, changed, zero]

theorem inspected (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (f : Nat) (hf : a.p_t.f_cap ≤ f) :
    (∃ t, inspect f (init a p) = some (t,some true) ∧ Good t.a.p_t ∧ post a t.a p true) ∨
    (∃ i, inspect f (init a p) = some ({init a p with v_i := i},none) ∧
       Missing a.p_t a.p_k ∧ (a.p_t.f_cap ≠ 0 → Stop a.p_t.f_keys.buf a.p_k i ∧
         a.p_t.f_keys.buf.data i = 0)) := by
  by_cases empty : a.p_t.f_cap = 0
  · refine Or.inr ⟨0,by simp [inspect,init,CL.branch,CL.ne,CL.get,CL.lit,CL.skip,empty],?_,by simp [empty]⟩
    simp [Missing, Maps, Entry, empty]
  obtain ⟨i,stop,run⟩ := search a p hv empty f hf
  let here := {init a p with v_i := i}
  have enter : inspect f (init a p) = rest1 f here := by
    have guard : CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit 0) (init a p) = some true := by
      simp [CL.ne,CL.get,CL.lit,init,empty]
    simp only [inspect,CL.branch,guard,Option.bind_some,if_true]
    rw [CL.seq_continue (t := {init a p with v_i := a.p_k % a.p_t.f_cap}), CL.seq_continue run]
    · rfl
    · simp [CL.assign,CL.umod,CL.get,init,empty]
  have readK := Heap.load_live hv.1.1.1.1.1 (stop_lt stop)
  by_cases zero : a.p_t.f_keys.buf.data i = 0
  ·
    refine Or.inr ⟨i,?_,absent hv.1 hk stop zero,fun _ => ⟨stop,zero⟩⟩
    rw [enter]
    simp [rest1,here,init,CL.branch,CL.eq,CL.get,CL.skip,readK,zero,Ne.symm hk]
  have key := stop.2.resolve_left zero
  have hi := Nat.lt_of_lt_of_eq (stop_lt stop) hv.1.2.1
  have hit : ¬ Missing a.p_t a.p_k := fun no => no _ ⟨hk,i,hi,key,rfl⟩
  have stable : ¬ NeedsGrowth a.p_t a.p_k := fun h => hit h.1
  obtain ⟨good,update⟩ := written hv.1 hk hv.2.1 hv.2.2 stop (fun h => False.elim (zero h))
  rw [overwrite key hk] at good update
  let o := {a.p_t with f_values := changed a.p_t.f_values i a.p_v}
  refine Or.inl ⟨{here with a := {a with p_t := o}},?_,good,?_⟩
  · rw [enter]
    simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,readK,key,
      Heap.store,hv.1.1.2.1.1.1,hv.1.2.2.1,hi,o,changed]
  · rw [post, if_neg hk, if_neg stable, if_neg hit]
    exact ⟨rfl,update,rfl,rfl,rfl,rfl⟩
end F_table_put
namespace F_table_put

private theorem take_branch {c : CL.Expr State Bool} {yes no tail : CL.Cmd State Bool}
    {f : Nat} {s : State} (test : c s = some true) :
    CL.seq (CL.branch c yes no) tail f s = CL.seq yes tail f s := by
  simp [CL.seq,CL.branch,test]

private theorem pass {a b tail : CL.Cmd State Bool} {f : Nat} {s t : State}
    (run : a f s = some (t,none)) :
    CL.seq (CL.seq a b) tail f s = CL.seq b tail f t := by
  unfold CL.seq
  simp [run]

theorem proved : Claim := by
  intro a p hv
  by_cases hk : a.p_k = 0
  · refine ⟨0,init a p,false,?_,hv.1,?_⟩
    · simp [body,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,hk]
    · simp [post,hk,init]
  let n := nextSize a.p_t.f_cap
  let f := a.p_t.f_cap + n + 2
  have enough : a.p_t.f_cap + n + 1 < f := Nat.lt_succ_self _
  refine ⟨f,?_⟩
  unfold body
  rw [CL.seq_continue (t := init a p),CL.seq_continue (t := init a p)]
  rotate_left
  · rfl
  · simp [CL.branch,CL.eq,CL.get,CL.lit,CL.skip,init,hk]
  rcases inspected a p hv hk f (by omega) with ⟨t,hit,good,update⟩ | ⟨i,run,missing,found⟩
  · unfold inspect at hit
    exact ⟨t,true,CL.seq_return hit,good,update⟩
  unfold inspect at run
  rw [CL.seq_continue run]
  let here := {init a p with v_i := i}
  by_cases limit : a.p_t.f_used ≥ a.p_t.f_cap / 2
  case neg =>
    have room : a.p_t.f_used < a.p_t.f_cap / 2 := by omega
    obtain ⟨stop,zero⟩ := found (by omega)
    obtain ⟨good,updated⟩ := written hv.1 hk hv.2.1 hv.2.2 stop (fun _ => room)
    rw [CL.seq_continue (t := here)]
    · refine ⟨_,true,place_run here f hv.1 stop zero,good,?_⟩
      rw [post,if_neg hk,if_neg (fun h => limit h.2),if_pos missing]
      refine ⟨rfl,updated,rfl,?_,rfl,rfl⟩
      simp [here,init,wrote,zero]
    · simp [here,init,CL.branch,CL.ge,CL.get,CL.udiv,CL.lit,CL.skip,limit]
  have need : NeedsGrowth a.p_t a.p_k := ⟨missing,limit⟩
  rw [take_branch]
  rotate_left
  · simp [init,CL.ge,CL.get,CL.udiv,CL.lit,limit]
  by_cases huge : a.p_t.f_cap > 1152921504606846975
  · refine ⟨here,false,?_,hv.1,?_⟩
    · simp [here,init,CL.seq,CL.branch,CL.ge,CL.gt,CL.get,CL.ret,CL.lit,CL.udiv,limit,huge]
    · rw [post,if_neg hk,if_pos need,if_pos (Or.inl huge)]
      exact ⟨rfl,rfl⟩
  obtain ⟨ka,va,_⟩ := hv.1.1
  have dbl : a.p_t.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have plus : a.p_t.f_cap * 2 + 1 ≤ maxWord := by unfold maxWord; omega
  have large : a.p_t.f_cap < n := by unfold n nextSize; split <;> omega
  have bytes : n ≤ maxWord / 8 := by unfold n nextSize maxWord; split <;> omega
  have pos : 0 < n := by omega
  have room : a.p_t.f_used < n/2 := by
    have := hv.1.2.2.2.1
    unfold n nextSize
    split <;> omega
  let start : State := ⟨a,p,i,n,0,0,false,false⟩
  rw [pass (t := here)]
  rotate_left
  · simp [here,init,CL.branch,CL.gt,CL.get,CL.lit,CL.skip,huge]
  rw [pass (t := {here with v_n := 15})]
  rotate_left
  · rfl
  rw [pass (t := start)]
  rotate_left
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [here,start,init,CL.branch,CL.ne,CL.assign,CL.mul,CL.add,CL.get,CL.lit,CL.skip,n,nextSize,z,dbl,plus]
  cases first : p 0 with
  | false =>
    refine ⟨⟨a,p,i,n,0,0,false,false⟩,false,?_,hv.1,?_⟩
    · rw [pass (t := start)]
      · simp [start,CL.seq,CL.branch,CL.ret,CL.lit,ka.1.2.1]
      · simp [start,CL.get,first,Heap.alloc_denied ka.1.2.1 pos bytes]
    · rw [post,if_neg hk,if_pos need,if_pos (Or.inr first)]
      exact ⟨rfl,rfl⟩
  | true =>
    have allowed : ¬ (a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false) := by simp [huge,first]
    let keys := {a.p_t.f_keys with issued := a.p_t.f_keys.issued+1, tmp := some (Buf.zero n)}
    let half : State := {start with a := {a with p_t := {a.p_t with f_keys := keys}}}
    rw [pass (t := half)]
    rotate_left
    · simp [half,start,keys,CL.get,first,Heap.alloc_permitted ka.1.2.1 pos bytes]
    rw [pass (t := half)]
    rotate_left
    · simp [half,start,keys,CL.branch,CL.skip]
    cases second : p 1 with
    | false =>
      let t := {a with p_t := rollback a.p_t}
      refine ⟨⟨t,p,i,n,0,0,true,false⟩,false,?_,hv.1,?_⟩
      · rw [pass (t := half)]
        · simp [half,start,keys,t,rollback,CL.seq,CL.branch,CL.ret,CL.lit,va.1.2.1,
            Heap.discard_pending ka.1.2.1]
        · simp [half,start,CL.get,second,Heap.alloc_denied va.1.2.1 pos bytes]
      · rw [post,if_neg hk,if_pos need,if_neg allowed,if_neg (by simp [second])]
        simp [t,rollback,Obj.issued,Obj.released,Nat.add_assoc]
    | true =>
      obtain ⟨h,x,y,migrate,sx,sy,ox,oy,ord,num,pairs⟩ := rehash a p i n f hv large bytes enough
      obtain ⟨z,installRun,ok,stop,zero⟩ :=
        commit a p i n h f x y hv hk missing (by omega) bytes room sx sy ox oy ord num pairs
      let m := replaced a.p_t n x y
      let s : State := ⟨{a with p_t := m},p,z,n,a.p_t.f_cap,h,true,true⟩
      obtain ⟨good,update⟩ := written ok hk hv.2.1 hv.2.2 stop (fun _ => room)
      rw [CL.seq_continue (t := s)]
      · refine ⟨_,true,place_run s f ok stop zero,good,?_⟩
        rw [post,if_neg hk,if_pos need,if_neg allowed,if_pos second]
        refine ⟨rfl,?_,rfl,?_,?_,rfl⟩
        · intro l v
          rw [update l v]
          exact or_congr Iff.rfl (and_congr Iff.rfl (pairs l v))
        · simp [s,m,wrote,replaced,install,zero]
        · simp [s,m,wrote,replaced,install,changed,Obj.issued]
          omega
      · let ready := staged a p i n 0 0 (Buf.zero n) (Buf.zero n)
        rw [CL.seq_continue (t := ready)]
        · rw [CL.seq_continue (t := ready)]
          · rw [CL.seq_continue (t := ready)]
            · exact (CL.seq_continue migrate).trans installRun
            · rfl
          · simp [ready,staged,CL.branch,CL.skip]
        · simp [ready,staged,half,keys,start,CL.get,second,Heap.alloc_permitted va.1.2.1 pos bytes]
end F_table_put
namespace F_table_destroy

theorem proved : Claim := by
  intro a p hv
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  let drained := fun h : Heap => (⟨h.issued,h.issued,Buf.zero 0,none,false⟩ : Heap)
  let t : Args := ⟨⟨drained a.p_t.f_keys,drained a.p_t.f_values,0,0,a.p_t.cancelled⟩⟩
  refine ⟨0,init t p,true,?_,?_,?_,?_⟩
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [body, init, CL.seq, CL.ret, CL.lit, CL.assign, Heap.free, Heap.clear,
        ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ha.1.count, hb.1.count, ks, vs, z, t, drained]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _, Nat.zero_le _, Nat.zero_le _⟩, initial⟩
  · simp [post, init, t, drained, Obj.issued, Obj.released, Maps, Entry]
  · exact ⟨rfl,rfl,rfl⟩

end F_table_destroy

namespace F_table_put

-- The failure after one successful allocation is atomic for the caller.
-- The history records that one short-lived block was allocated and freed.
theorem second_failure (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (need : NeedsGrowth a.p_t a.p_k) (small : a.p_t.f_cap ≤ 1152921504606846975)
    (first : p 0 = true) (second : p 1 = false) :
    ∃ f t, body f (init a p) = some (t, some false) ∧ Good t.a.p_t ∧
      t.a = {a with p_t := rollback a.p_t} ∧
      t.a.p_t.f_keys = a.p_t.f_keys ∧ t.a.p_t.f_values = a.p_t.f_values ∧
      t.a.p_t.f_cap = a.p_t.f_cap ∧ t.a.p_t.f_used = a.p_t.f_used ∧
      t.a.p_t.issued = a.p_t.issued + 1 ∧ t.a.p_t.released = a.p_t.released + 1 := by
  obtain ⟨f,t,r,run,ok,result⟩ := proved a p hv
  simp only [post, if_neg hk, if_pos need, Nat.not_lt.mpr small, first, second,
    Bool.true_eq_false, Bool.false_eq_true, or_self, if_false] at result
  obtain ⟨rfl,eq,counts⟩ := result
  exact ⟨f,t,run,ok,eq,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,counts⟩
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

namespace CM
open CL Project

inductive Op where
  | get (k old : Nat)
  | put (k v : Nat)
  deriving DecidableEq, Repr

def Op.key : Op → Nat
  | .get k _ => k
  | .put k _ => k

def Op.valid : Op → Prop
  | .get k old => k ≤ maxWord ∧ old ≤ maxWord
  | .put k v => k ≤ maxWord ∧ v ≤ maxWord

inductive Reply where
  | get (found : Bool) (value : Nat)
  | put (ok : Bool)
  deriving DecidableEq, Repr

abbrev View := Nat → Option Nat

-- This logical snapshot has no role in native execution.
def readPrefix (o : Obj) (k : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    if k ≠ 0 ∧ o.f_keys.buf.data n = k then some (o.f_values.buf.data n)
    else readPrefix o k n

def view (o : Obj) : View := fun k => readPrefix o k o.f_cap

inductive Spec : View → Op → Reply → View → Prop where
  | hit {m : View} {k old v : Nat} (seen : m k = some v) :
      Spec m (.get k old) (.get true v) m
  | miss {m : View} {k old : Nat} (seen : m k = none) :
      Spec m (.get k old) (.get false old) m
  | write {m : View} {k v : Nat} (nz : k ≠ 0) :
      Spec m (.put k v) (.put true) (fun x => if x = k then some v else m x)
  | failed {m : View} {k v : Nat} :
      Spec m (.put k v) (.put false) m

def getArgs (o : Obj) (k old : Nat) : F_table_get.Args :=
  ⟨o,k,⟨1,fun _ => old⟩⟩

-- Every successful evaluation of the generated C body is eligible.
-- No postcondition or shard invariant is assumed by these constructors.
inductive Exec : Obj → Op → Permit → Reply → Obj → Prop where
  | get {o : Obj} {k old : Nat} {p : Permit} {f : Nat} {u : F_table_get.State} {r : Bool}
      (run : F_table_get.body f (F_table_get.init (getArgs o k old) p) = some (u,some r)) :
      Exec o (.get k old) p (.get r (u.a.p_out.data 0)) u.a.p_t
  | put {o : Obj} {k v : Nat} {p : Permit} {f : Nat} {u : F_table_put.State} {r : Bool}
      (run : F_table_put.body f (F_table_put.init ⟨o,k,v⟩ p) = some (u,some r)) :
      Exec o (.put k v) p (.put r) u.a.p_t

def Destroy (o t : Obj) : Prop :=
  ∃ f u, F_table_destroy.body f (F_table_destroy.init ⟨o⟩ (fun _ => true)) =
    some (u,some true) ∧ u.a.p_t = t

theorem empty_good : Good Obj.empty := good_empty

theorem empty_view : view Obj.empty = fun _ => none := rfl

-- The sequential certificate gives one successful fuel budget. Stability
-- lifts its postcondition to every successful run, including nested loops.
private def Stable {S : Type} (c : CL.Cmd S Bool) : Prop :=
  ∀ {f g : Nat} {s : S} {z : S × Option Bool}, f ≤ g → c f s = some z → c g s = some z

section
variable {S : Type} {a b : CL.Cmd S Bool} {c : CL.Expr S Bool}

private theorem stableSeq (ha : Stable a) (hb : Stable b) : Stable (seq a b) := by
  intro f g s z fg run
  cases h : a f s with
  | none => simp [seq,h] at run
  | some pair =>
    have h' := ha fg h
    obtain ⟨t,r⟩ := pair
    cases r with
    | none =>
      simp only [seq,h,Option.bind_eq_bind,Option.bind] at run
      simpa [seq,h'] using hb fg run
    | some => simp [seq,h] at run; simp [seq,h']; exact run

private theorem stableBranch (ha : Stable a) (hb : Stable b) : Stable (branch c a b) := by
  intro f g s z fg run
  cases h : c s with
  | none => simp [branch,h] at run
  | some x =>
    cases x <;> simp [branch,h] at run ⊢
    · exact hb fg run
    · exact ha fg run

private theorem stableLoop (ha : Stable a) : Stable (loop c a) := by
  intro f g s z fg run
  induction f generalizing g s with
  | zero => simp [loop] at run
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      have le := Nat.le_of_succ_le_succ fg
      cases test : c s with
      | none => simp [loop,test] at run
      | some x =>
        cases x with
        | false => simp [loop,test] at run ⊢; exact run
        | true =>
          cases h : a f s with
          | none => simp [loop,test,h] at run
          | some pair =>
            have h' := ha le h
            obtain ⟨t,r⟩ := pair
            cases r <;> simp [loop,test,h,h'] at run ⊢
            · exact ih le run
            · exact run

private theorem postOfRun {s : S} {P : S → Bool → Prop} {f : Nat} {t : S} {r : Bool}
    (st : Stable a) (total : Total a s P) (run : a f s = some (t,some r)) : P t r := by
  obtain ⟨g,u,b',exec,post⟩ := total
  have eq := (st (Nat.le_max_left f g) run).symm.trans (st (Nat.le_max_right f g) exec)
  cases eq
  exact post
end

private theorem put_stable : Stable F_table_put.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem get_stable : Stable F_table_get.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem destroy_stable : Stable F_table_destroy.body := by
  repeat' first | apply stableSeq | exact fun _ h => h

private theorem valid_get {o : Obj} {k old : Nat} (h : Good o) (valid : (Op.get k old).valid) :
    F_table_get.valid (getArgs o k old) :=
  ⟨h,valid.1,⟨by change 1 ≤ maxWord / 8; decide,fun _ _ => valid.2⟩,by change 0 < 1; decide⟩

theorem exists_exec {o : Obj} {op : Op} (h : Good o) (valid : op.valid) (p : Permit) :
    ∃ r t, Exec o op p r t := by
  cases op with
  | get k old =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_get _ p (valid_get h valid)
    exact ⟨_,_,.get run⟩
  | put k v =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩
    exact ⟨_,_,.put run⟩

theorem exists_destroy {o : Obj} (h : Good o) : ∃ t, Destroy o t := by
  obtain ⟨f,u,r,run,_,post,_⟩ := checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩
  exact ⟨_,f,u,by rw [run,post.1],rfl⟩

theorem destroyed {o t : Obj} (h : Good o) (e : Destroy o t) :
    Good t ∧ Drained t ∧ t.issued = o.issued ∧ t.released = o.issued := by
  obtain ⟨f,u,run,rfl⟩ := e
  obtain ⟨ok,post,drained⟩ :=
    postOfRun (a := F_table_destroy.body) destroy_stable (checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩) run
  exact ⟨ok,drained,post.2.2.2.1,post.2.2.2.2.1⟩

private theorem prefix_maps {o : Obj} {k v n : Nat} (h : Good o) (limit : n ≤ o.f_cap) :
    readPrefix o k n = some v ↔ Entry o.f_keys.buf o.f_values.buf n k v := by
  induction n with
  | zero => simp [readPrefix,Entry]
  | succ n ih =>
    have step := ih (by omega)
    rw [readPrefix]
    split
    next present =>
      obtain ⟨nz,key⟩ := present
      constructor
      · intro value
        exact ⟨nz,n,Nat.lt_succ_self _,key,Option.some.inj value⟩
      · rintro ⟨_,i,lt,ki,vi⟩
        have a : Maps o k (o.f_values.buf.data n) := ⟨nz,n,limit,key,rfl⟩
        have b : Maps o k v := ⟨nz,i,Nat.lt_of_lt_of_le lt limit,ki,vi⟩
        exact congrArg some (maps_unique h a b)
    next absent =>
      rw [step]
      constructor
      · rintro ⟨nz,i,lt,ki,vi⟩
        exact ⟨nz,i,by omega,ki,vi⟩
      · rintro ⟨nz,i,lt,ki,vi⟩
        have ne : i ≠ n := by rintro rfl; exact absent ⟨nz,ki⟩
        exact ⟨nz,i,by omega,ki,vi⟩

theorem view_maps {o : Obj} (h : Good o) (k v : Nat) : view o k = some v ↔ Maps o k v :=
  prefix_maps h (Nat.le_refl _)

theorem view_missing {o : Obj} (h : Good o) (k : Nat) : view o k = none ↔ Missing o k := by
  constructor
  · intro missing v seen
    have e := (view_maps h k v).mpr seen
    simp [missing] at e
  · intro missing
    cases seen : view o k with
    | none => rfl
    | some v => exact False.elim (missing v ((view_maps h k v).mp seen))

private theorem updated_view {o t : Obj} {k v : Nat} (h : Good o) (ok : Good t)
    (changeMap : Updated o t k v) :
    view t = fun x => if x = k then some v else view o x := by
  funext x
  by_cases same : x = k
  · subst x
    rw [if_pos rfl]
    exact (view_maps ok _ _).mpr ((changeMap k v).mpr (.inl ⟨rfl,rfl⟩))
  · rw [if_neg same]
    cases seen : view o x with
    | none =>
      apply (view_missing ok x).mpr
      intro y member
      rcases (changeMap x y).mp member with new | old
      · exact same new.1
      · exact (view_missing h x).mp seen y old.2
    | some y =>
      exact (view_maps ok x y).mpr ((changeMap x y).mpr (.inr ⟨same,(view_maps h x y).mp seen⟩))

private theorem put_result {o : Obj} {k v : Nat} {p : Permit} {r : Bool}
    {t : F_table_put.Args} (post : F_table_put.post ⟨o,k,v⟩ t p r) :
    (r = true ∧ k ≠ 0 ∧ Updated o t.p_t k v) ∨
    (r = false ∧ (k = 0 ∨ (NeedsGrowth o k ∧
      (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
        (t.p_t = o ∨ t.p_t = rollback o)) := by
  unfold F_table_put.post at post
  split at post
  next zero => exact .inr ⟨post.1,.inl zero,.inl (congrArg F_table_put.Args.p_t post.2)⟩
  next nz =>
    split at post
    next need =>
      split at post
      next denied =>
        have fail : o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false :=
          denied.elim Or.inl (fun no => .inr (.inl no))
        exact .inr ⟨post.1,.inr ⟨need,fail⟩,.inl (congrArg F_table_put.Args.p_t post.2)⟩
      next =>
        split at post
        next => exact .inl ⟨post.1,nz,post.2.1⟩
        next no =>
          have denied : p 1 = false := Bool.eq_false_iff.mpr no
          exact .inr ⟨post.1,.inr ⟨need,.inr (.inr denied)⟩,.inr (congrArg F_table_put.Args.p_t post.2.1)⟩
    next => exact .inl ⟨post.1,nz,post.2.1⟩

theorem put_failure {o t : Obj} {k v : Nat} {p : Permit} (h : Good o)
    (valid : (Op.put k v).valid) (e : Exec o (.put k v) p (.put false) t) :
    (k = 0 ∨ (NeedsGrowth o k ∧ (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
      (t = o ∨ t = rollback o) := by
  cases e with
  | put run =>
    obtain ⟨_,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    rcases put_result post with yes | no
    · exact Bool.noConfusion yes.1
    · exact no.2

private theorem rollback_view (o : Obj) : view (rollback o) = view o := by
  funext k
  unfold view
  have equal (n : Nat) : readPrefix (rollback o) k n = readPrefix o k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readPrefix,readPrefix,ih]
      rfl
  exact equal _

theorem refines {o t : Obj} {op : Op} {p : Permit} {r : Reply} (h : Good o)
    (valid : op.valid) (e : Exec o op p r t) : Good t ∧ Spec (view o) op r (view t) := by
  cases e with
  | @get k old _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_get.body) get_stable
      (checked_table_get _ p (valid_get h valid)) run
    refine ⟨ok,?_⟩
    unfold F_table_get.post at post
    split at post
    next hit =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.2
      rw [hit,same]
      exact .hit ((view_maps h _ _).mpr post.1)
    next miss =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.1
      have out : u.a.p_out.data 0 = old := congrArg (fun a : F_table_get.Args => a.p_out.data 0) post.1
      rw [Bool.eq_false_iff.mpr miss,same,out]
      exact .miss ((view_missing h _).mpr post.2)
  | @put k v _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    refine ⟨ok,?_⟩
    rcases put_result post with yes | no
    · rw [yes.1,updated_view h ok yes.2.2]
      exact .write yes.2.1
    · have unchanged : view u.a.p_t = view o := by
        rcases no.2.2 with same | cancel
        · rw [same]
        · rw [cancel,rollback_view]
      rw [no.1,unchanged]
      exact .failed

end CM

namespace CM
open CL Project

abbrev Tables := Nat → Obj
def index (n : Nat) (op : Op) := op.key % n
def contents (n : Nat) (b : Tables) : View := fun k => view (b (k % n)) k
def set {α : Type} (b : Nat → α) (i : Nat) (x : α) := fun j => if j = i then x else b j

-- A call identifier is fresh for each invocation, even on a reused thread.
inductive Phase where
  | idle
  | waiting (op : Op)
  | locked (op : Op)
  | applied (op : Op) (reply : Reply)
  | ready (op : Op) (reply : Reply)
  | returned (op : Op) (reply : Reply)
  deriving DecidableEq

def Phase.holds (n i : Nat) : Phase → Prop
  | .locked op | .applied op _ => index n op = i
  | _ => False

def Phase.ok : Phase → Prop
  | .idle => True
  | .waiting op | .locked op | .applied op _ | .ready op _ | .returned op _ => op.valid

def Phase.inactive : Phase → Prop
  | .idle | .returned _ _ => True
  | _ => False

structure State where
  tables : Tables
  phase : Nat → Phase

def initial : State := ⟨fun _ => Obj.empty,fun _ => .idle⟩
def State.move (s : State) (a : Nat) (p : Phase) : State := {s with phase := set s.phase a p}
def State.quiet (s : State) := ∀ a, (s.phase a).inactive

def Free (n : Nat) (s : State) (i : Nat) : Prop :=
  ∀ a, ¬ Phase.holds n i (s.phase a)

-- Only invocations and responses are observable. Include a distinct hidden
-- linearization event, with its own call identifier, for each actual commit.
inductive Event where
  | invoke (a : Nat) (op : Op)
  | point (a : Nat) (op : Op) (r : Reply)
  | reply (a : Nat) (r : Reply)
  | silent
  deriving DecidableEq, Repr

def visible : Event → Option Event
  | .invoke a op => some (.invoke a op)
  | .reply a r => some (.reply a r)
  | _ => none

def pointOnly : Event → Option (Op × Reply)
  | .point _ op r => some (op,r)
  | _ => none

def localEvent (a : Nat) (e : Event) : Option Event :=
  match e with
  | .invoke b _ | .point b _ _ | .reply b _ => if a = b then some e else none
  | .silent => none

-- Independent reference definition. A witness adds hidden sequential operations
-- without changing the public trace. Per-ID lists pin each operation to its
-- own invocation/response interval, including the exact arguments and reply.
inductive Legal (a : Nat) : List Event → Prop where
  | absent : Legal a []
  | pending (op) : Legal a [.invoke a op]
  | decided (op r) : Legal a [.invoke a op,.point a op r]
  | finished (op r) : Legal a [.invoke a op,.point a op r,.reply a r]

inductive Serial : List (Op × Reply) → View → Prop where
  | empty : Serial [] (fun _ => none)
  | next {log m op r t} (prior : Serial log m) (action : Spec m op r t) :
      Serial (log ++ [(op,r)]) t

def Linearizable (observed : List Event) (answer : View) : Prop :=
  ∃ witness : List Event, witness.filterMap visible = observed ∧
    (∀ a, Legal a (witness.filterMap (localEvent a))) ∧
    Serial (witness.filterMap pointOnly) answer

def Phase.events (a : Nat) : Phase → List Event
  | .idle => []
  | .waiting op | .locked op => [.invoke a op]
  | .applied op r | .ready op r => [.invoke a op,.point a op r]
  | .returned op r => [.invoke a op,.point a op r,.reply a r]

-- Acquisition and release are distinct steps. A response may be delayed
-- past another operation on the same key after unlock.
inductive Step (n : Nat) : State → Event → State → Prop where
  | invoke {s : State} (a : Nat) (op : Op)
      (fresh : s.phase a = .idle) (valid : op.valid) :
      Step n s (.invoke a op) (s.move a (.waiting op))
  | acquire {s : State} (a : Nat) (op : Op)
      (wait : s.phase a = .waiting op) (free : Free n s (index n op)) :
      Step n s .silent (s.move a (.locked op))
  | applyOp {s : State} (a : Nat) (op : Op) (p : Permit) (r : Reply) (o : Obj)
      (lock : s.phase a = .locked op)
      (ran : Exec (s.tables (index n op)) op p r o) :
      Step n s (.point a op r)
        ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩
  | unlock {s : State} (a : Nat) (op : Op) (r : Reply)
      (done : s.phase a = .applied op r) :
      Step n s .silent (s.move a (.ready op r))
  | respond {s : State} (a : Nat) (op : Op) (r : Reply)
      (ready : s.phase a = .ready op r) :
      Step n s (.reply a r) (s.move a (.returned op r))

inductive History (n : Nat) : List Event → State → Prop where
  | start : History n [] initial
  | next {es s e t} (before : History n es s) (step : Step n s e t) :
      History n (es ++ [e]) t

structure Safe (n : Nat) (s : State) : Prop where
  good : ∀ i, Good (s.tables i)
  valid : ∀ a, (s.phase a).ok
  unique : ∀ i a b, Phase.holds n i (s.phase a) → Phase.holds n i (s.phase b) → a = b

end CM

namespace CM
open CL Project

variable {n : Nat} {s t : State} {e : Event} {es : List Event}

theorem routed (pos : 0 < n) (op : Op) : index n op < n :=
  Nat.mod_lt _ pos

private theorem lift_view {b : Tables} {op : Op} {r : Reply} {o : Obj}
    (action : Spec (view (b (index n op))) op r (view o)) :
    Spec (contents n b) op r (contents n (set b (index n op) o)) := by
  have readOnly (same : view o = view (b (index n op))) :
      contents n (set b (index n op) o) = contents n b := by
    funext x
    unfold contents set
    split
    next h => rw [same,h]
    next => rfl
  generalize h : view o = m at action
  cases action with
  | hit seen => rw [readOnly h]; exact .hit seen
  | miss seen => rw [readOnly h]; exact .miss seen
  | failed => rw [readOnly h]; exact .failed
  | @write k v nz =>
    have update : contents n (set b (index n (.put k v)) o) =
        fun x => if x = k then some v else contents n b x := by
      funext x
      by_cases same : x % n = k % n
      · simp only [contents,set,index,Op.key,same,if_true,h]
      · have ne : x ≠ k := by intro eq; exact same (congrArg (· % n) eq)
        simp [contents,set,index,Op.key,same,ne]
    rw [update]
    exact .write nz

private theorem changed (h : Safe n s) (a : Nat) (q : Phase) (b : Tables)
    (valid : q.ok) (good : ∀ i, Good (b i))
    (held : ∀ i, Phase.holds n i q → Phase.holds n i (s.phase a) ∨ Free n s i) :
    Safe n ⟨b,set s.phase a q⟩ := by
  refine ⟨good,?_,?_⟩
  · intro j
    by_cases same : j = a <;> simp [set,same,valid,h.valid]
  · intro i j k hj hk
    simp only [set] at hj hk
    by_cases u : j = a
    · subst j
      by_cases v : k = a
      · exact v.symm
      rw [if_neg v] at hk
      rw [if_pos rfl] at hj
      rcases held i hj with old|free
      · exact h.unique i a k old hk
      · exact False.elim (free k hk)
    rw [if_neg u] at hj
    by_cases v : k = a
    · subst k
      rw [if_pos rfl] at hk
      rcases held i hk with old|free
      · exact h.unique i j a hj old
      · exact False.elim (free j hj)
    rw [if_neg v] at hk
    exact h.unique i j k hj hk

theorem start_safe (n : Nat) : Safe n initial :=
  ⟨fun _ => empty_good,fun _ => True.intro,fun _ _ _ h => False.elim h⟩

theorem preservation (h : Safe n s) (step : Step n s e t) : Safe n t := by
  cases step with
  | invoke a op fresh valid =>
    exact changed h a (.waiting op) _ valid h.good (fun _ impossible => False.elim impossible)
  | acquire a op wait free =>
    have ok := h.valid a
    rw [wait] at ok
    apply changed h a (.locked op) _ ok h.good
    intro i hi
    exact .inr (by rw [← show index n op = i from hi]; exact free)
  | applyOp a op p r o lock ran =>
    have ok := h.valid a
    rw [lock] at ok
    apply changed h a (.applied op r) _ ok
    · intro i
      unfold set
      split
      · exact (refines (h.good _) ok ran).1
      · exact h.good _
    · exact fun _ held => .inl (by rw [lock]; exact held)
  | unlock a op r done =>
    have ok := h.valid a
    rw [done] at ok
    exact changed h a (.ready op r) _ ok h.good (fun _ impossible => False.elim impossible)
  | respond a op r ready =>
    have ok := h.valid a
    rw [ready] at ok
    exact changed h a (.returned op r) _ ok h.good (fun _ impossible => False.elim impossible)

theorem safe (hist : History n es s) : Safe n s := by
  induction hist with
  | start => exact start_safe _
  | next _ step ih => exact preservation ih step

theorem serialized (hist : History n es s) :
    Serial (es.filterMap pointOnly) (contents n s.tables) := by
  induction hist with
  | start => exact .empty
  | next before step ih =>
    rw [List.filterMap_append]
    cases step with
    | applyOp a op p r o lock ran =>
      have h := safe before
      have ok := h.valid a
      rw [lock] at ok
      exact .next ih (lift_view (refines (h.good _) ok ran).2)
    | _ => simpa [pointOnly,State.move] using ih

theorem per_call (hist : History n es s) (id : Nat) :
    es.filterMap (localEvent id) = (s.phase id).events id := by
  induction hist with
  | start => rfl
  | next _ step ih =>
    rw [List.filterMap_append,ih]
    cases step with
    | invoke a op fresh _ =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,fresh,Phase.events]
    | acquire a op wait _ =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,wait,Phase.events]
    | applyOp a op p r o lock _ =>
      by_cases h : id = a <;> simp [set,localEvent,h,lock,Phase.events]
    | unlock a op r done =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,done,Phase.events]
    | respond a op r ready =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,ready,Phase.events]

theorem linearizable (hist : History n es s) :
    Linearizable (es.filterMap visible) (contents n s.tables) := by
  refine ⟨es,rfl,?_,serialized hist⟩
  intro id
  rw [per_call hist]
  cases s.phase id <;> constructor

end CM

namespace CM
open Project

variable {n : Nat} {s t : State} {es : List Event}

-- A point in any prefix must be emitted by the sole owner of that shard.
-- This is proved from the step rules and reachable states.
theorem owner {a : Nat} {op : Op} {r : Reply} (hist : History n es s)
    (act : Step n s (.point a op r) t) :
    s.phase a = .locked op ∧ t.phase a = .applied op r ∧
    (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
    (∀ i, i ≠ index n op → t.tables i = s.tables i) := by
  cases act with
  | applyOp _ _ _ _ _ lock _ =>
    refine ⟨lock,by simp [set],?_,fun i ne => by simp [set,ne]⟩
    exact fun b held => (safe hist).unique _ b a held (by rw [lock]; exact rfl)

-- Even while other operations interleave, nothing can change a protected
-- table except the owner's own point. Includes the interval before release.
theorem protected_table {i a : Nat} {e : Event} (hist : History n es s)
    (held : Phase.holds n i (s.phase a)) (step : Step n s e t)
    (other : ∀ op r, e ≠ .point a op r) : t.tables i = s.tables i := by
  cases step with
  | applyOp b op p r o lock run =>
    have ne : i ≠ index n op := by
      intro eq
      have same := (safe hist).unique i b a (by rw [lock]; exact eq.symm) held
      exact other op r (by rw [same])
    simp [set,ne]
  | _ => rfl

private theorem swap {α : Type} (b : Nat → α) (i j : Nat) (x y : α) (ne : i ≠ j) :
    set (set b i x) j y = set (set b j y) i x := by
  funext k
  by_cases eq : k = i
  · simp [eq,set,ne]
  · simp [eq,set]

def commit (n : Nat) (s : State) (a : Nat) (op : Op) (r : Reply) (o : Obj) : State :=
  ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩

-- Once two distinct owners hold locks both orders can execute, even if
-- one or both extracted operations grow, fail allocation or roll back.
theorem commute {a b : Nat} {x y : Op} (hist : History n es s) (diff : a ≠ b)
    (ax : s.phase a = .locked x) (byy : s.phase b = .locked y) (p q : Permit) :
    index n x ≠ index n y ∧ ∃ r w u v z,
      Step n s (.point a x r) u ∧ Step n s (.point b y w) v ∧
      Step n u (.point b y w) z ∧ Step n v (.point a x r) z ∧
      Exec (s.tables (index n x)) x p r (u.tables (index n x)) ∧
      Exec (s.tables (index n y)) y q w (v.tables (index n y)) := by
  have h := safe hist
  have ne : index n x ≠ index n y := by
    intro eq
    exact diff (h.unique (index n x) a b (by rw [ax]; exact rfl) (by rw [byy]; exact eq.symm))
  have vx := h.valid a
  have vy := h.valid b
  rw [ax] at vx
  rw [byy] at vy
  obtain ⟨r,o,rx⟩ := exists_exec (h.good (index n x)) vx p
  obtain ⟨w,d,ry⟩ := exists_exec (h.good (index n y)) vy q
  let u := commit n s a x r o
  let v := commit n s b y w d
  have same : commit n u b y w d = commit n v a x r o := by
    simp only [u,v,commit]
    rw [swap _ _ _ _ _ ne,swap _ _ _ _ _ diff]
  refine ⟨ne,r,w,u,v,commit n u b y w d,.applyOp a x p r o ax rx,.applyOp b y q w d byy ry,?_,?_,?_,?_⟩
  · exact .applyOp b y q w d (by simp [u,commit,set,diff.symm,byy])
      (by simpa [u,commit,set,ne.symm] using ry)
  · rw [same]
    exact .applyOp a x p r o (by simp [v,commit,set,diff,ax])
      (by simpa [v,commit,set,ne] using rx)
  · simpa [u,commit,set] using rx
  · simpa [v,commit,set] using ry

-- Demonstrate actual overlap for any two operations routed to different
-- shards. This rules out a model that serializes all acquisitions globally.
theorem overlap (n : Nat) (x y : Op) (vx : x.valid) (vy : y.valid)
    (diff : index n x ≠ index n y) :
    ∃ s, History n [.invoke 0 x,.invoke 1 y,.silent,.silent] s ∧
      s.phase 0 = .locked x ∧ s.phase 1 = .locked y := by
  let s := (initial.move 0 (.waiting x)).move 1 (.waiting y)
  have h : History n [.invoke 0 x,.invoke 1 y] s :=
    .next (.next .start (.invoke 0 x rfl vx)) (.invoke 1 y rfl vy)
  have free : Free n s (index n x) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  have u := h.next (.acquire 0 x rfl free)
  have other : Free n (s.move 0 (.locked x)) (index n y) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  exact ⟨_,u.next (.acquire 1 y rfl other),rfl,rfl⟩

-- For an observed failed write, only allocation accounting can change.
theorem failed_point {id k v : Nat} (hist : History n es s)
    (step : Step n s (.point id (.put k v) (.put false)) t) :
    (k = 0 ∨ NeedsGrowth (s.tables (k % n)) k) ∧
    (t.tables (k % n) = s.tables (k % n) ∨ t.tables (k % n) = rollback (s.tables (k % n))) ∧
    (∀ j, j ≠ k % n → t.tables j = s.tables j) ∧ contents n t.tables = contents n s.tables := by
  have other := (owner hist step).2.2.2
  cases step with
  | applyOp _ _ p _ o lock run =>
    have h := safe hist
    have ok := h.valid id
    rw [lock] at ok
    obtain ⟨reason,unchanged⟩ := put_failure (h.good _) ok run
    refine ⟨reason.imp_right And.left,?_,other,?_⟩
    · simpa [set,index,Op.key] using unchanged
    · have eq : view o = view (s.tables (k % n)) := by
        have spec := (refines (op := .put k v) (h.good _) ok run).2
        generalize hv : view o = m at spec
        cases spec
        rfl
      funext x
      simp only [contents,set,index,Op.key]
      split
      next same => rw [eq,same]
      next => rfl

end CM

namespace CM
open Project

variable {n : Nat} {s t : State} {e : Event} {es : List Event}

def Event.internal : Event → Prop
  | .invoke _ _ => False
  | _ => True

theorem progress (h : Safe n s) (busy : ¬ s.quiet) (p : Permit) :
    ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op))) := by
  by_cases any : ∃ i a, Phase.holds n i (s.phase a)
  · obtain ⟨i,a,held⟩ := any
    have valid := h.valid a
    cases eq : s.phase a with
    | locked op =>
      rw [eq] at valid
      obtain ⟨r,o,run⟩ := exists_exec (h.good (index n op)) valid p
      refine ⟨_,_,.applyOp a op p r o eq run,True.intro,?_⟩
      intro j x y same
      cases same
      simpa [set] using run
    | applied op r => exact ⟨_,_,.unlock a op r eq,True.intro,by intros; contradiction⟩
    | _ => simp [eq,Phase.holds] at held
  · obtain ⟨a,active⟩ := Classical.not_forall.mp busy
    cases eq : s.phase a with
    | waiting op => exact ⟨_,_,.acquire a op eq (fun b held => any ⟨_,b,held⟩),True.intro,by intros; contradiction⟩
    | ready op r => exact ⟨_,_,.respond a op r eq,True.intro,by intros; contradiction⟩
    | locked op => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | applied op r => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | _ => simp [eq,Phase.inactive] at active

-- Four remaining transitions after invoking a call. Bound depends on the
-- finite support of call IDs, not on the size of the key or worker domains.
def Phase.cost : Phase → Nat
  | .waiting _ => 4
  | .locked _ => 3
  | .applied _ _ => 2
  | .ready _ _ => 1
  | _ => 0

def work (q : Nat → Phase) : Nat → Nat
  | 0 => 0
  | b+1 => work q b + (q b).cost

def Bounded (s : State) (b : Nat) := ∀ i, b ≤ i → s.phase i = .idle

theorem finite_ids (hist : History n es s) : ∃ b, Bounded s b := by
  induction hist with
  | start => exact ⟨0,fun _ _ => rfl⟩
  | next _ step ih =>
    obtain ⟨b,support⟩ := ih
    cases step with
    | invoke a | acquire a | applyOp a | unlock a | respond a =>
      refine ⟨max b (a+1),fun i hi => ?_⟩
      simpa [State.move,set,show i ≠ a by omega] using support i (by omega)

private theorem one_less (q : Nat → Phase) (a : Nat) (p : Phase)
    (less : (q a).cost = p.cost + 1) (b : Nat) :
    work q b = work (set q a p) b + if a < b then 1 else 0 := by
  induction b with
  | zero => simp [work]
  | succ b ih =>
    rw [work,work,ih]
    by_cases eq : b = a
    · subst b
      simp [set,less,Nat.add_assoc]
    · simp only [set, if_neg eq]
      split <;> split <;> omega

theorem decreases {b : Nat} (bound : Bounded s b) (step : Step n s e t) (internal : e.internal) :
    Bounded t b ∧ work s.phase b = work t.phase b + 1 := by
  have update (a : Nat) (p : Phase) (less : (s.phase a).cost = p.cost + 1) :
      (∀ i, b ≤ i → set s.phase a p i = .idle) ∧
      work s.phase b = work (set s.phase a p) b + 1 := by
    have small : a < b := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [bound a ge] at less
      simp [Phase.cost] at less
    exact ⟨fun i hi => by simp [set,show i ≠ a by omega,bound i hi],
      by simpa [small] using one_less _ _ _ less b⟩
  cases step with
  | invoke => exact False.elim internal
  | acquire a op wait _ => exact update a (.locked op) (by rw [wait]; rfl)
  | applyOp a op _ r _ lock _ => exact update a (.applied op r) (by rw [lock]; rfl)
  | unlock a op r done => exact update a (.ready op r) (by rw [done]; rfl)
  | respond a op r ready => exact update a (.returned op r) (by rw [ready]; rfl)

-- Once admissions stop, all pending operations can finish. A suffix contains
-- no new invocations. Arbitrarily many new calls are allowed before that.
theorem drain_bound {b k : Nat} (hist : History n es s) (bound : Bounded s b)
    (fuel : work s.phase b ≤ k) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧
      (∀ e ∈ suffix, Event.internal e) ∧ suffix.length ≤ k := by
  induction k generalizing es s with
  | zero =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨_,_,step,i,_⟩ := progress (safe hist) quiet (fun _ => false)
    have := (decreases bound step i).2
    omega
  | succ k ih =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨e,t,step,i,_⟩ := progress (safe hist) quiet (fun _ => true)
    obtain ⟨support,cost⟩ := decreases bound step i
    obtain ⟨tail,u,last,done,inner,len⟩ := ih (hist.next step) support (by omega)
    refine ⟨e::tail,u,by simpa using last,done,?_,by simp [len]⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq.symm ▸ i
    · exact inner x mem

theorem drain (hist : History n es s) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧ (∀ e ∈ suffix, Event.internal e) := by
  obtain ⟨b,h⟩ := finite_ids hist
  obtain ⟨suffix,t,hist',quiet,all,_⟩ := drain_bound hist h (Nat.le_refl _)
  exact ⟨suffix,t,hist',quiet,all⟩
end CM

namespace CM
open CL Project

-- Width validation and allocation size use the target layout asserted in C.
def WidthOK (n : Nat) : Prop := 0 < n ∧ n ≤ 256 ∧ (n &&& (n - 1)) = 0

theorem size_safe {n : Nat} (valid : WidthOK n) :
    0 < 64 + n*128 ∧ 64 + n*128 ≤ maxWord ∧ (64 + n*128) % 64 = 0 ∧
    ∀ i, i < n → 64 + i*128 + 128 ≤ 64 + n*128 := by
  obtain ⟨lo,hi,_⟩ := valid
  unfold maxWord
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i lt
  omega

structure Startup where
  allocd : Bool
  freed : Bool
  initialized : List Nat
  unwound : List Nat
  published : Option State

-- The initialized prefix stops on the first denied mutex initialization.
def prefixLen (p : Permit) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := prefixLen p n
    if i = n ∧ p n = true then n+1 else i

def unwind : Nat → List Nat
  | 0 => []
  | n+1 => n :: unwind n

theorem unwind_order (n : Nat) : unwind n = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unwind,ih,List.range_succ]

def create (n : Nat) (alloc : Bool) (p : Permit) : Startup :=
  if 0 < n ∧ n ≤ 256 ∧ (n &&& (n - 1)) = 0 ∧ alloc = true then
    let i := prefixLen p n
    if i = n then ⟨true,false,List.range i,[],some initial⟩
    else ⟨true,true,List.range i,unwind i,none⟩
  else ⟨false,false,[],[],none⟩

theorem initialized_prefix (n : Nat) (p : Permit) :
    prefixLen p n ≤ n ∧ (∀ i, i < prefixLen p n → p i = true) ∧
    (prefixLen p n < n → p (prefixLen p n) = false) := by
  induction n with
  | zero => simp [prefixLen]
  | succ n ih =>
    obtain ⟨le,ok,no⟩ := ih
    rw [prefixLen]
    split
    next yes =>
      refine ⟨Nat.le_refl _,?_,by omega⟩
      intro i lt
      by_cases eq : i = n
      · exact eq.symm ▸ yes.2
      · exact ok _ (by omega)
    next stop =>
      refine ⟨by omega,ok,?_⟩
      intro _
      by_cases eq : prefixLen p n = n
      · rw [eq]
        exact Bool.eq_false_iff.mpr fun permit => stop ⟨eq,permit⟩
      · exact no (by omega)

theorem startup_safe (n : Nat) (alloc : Bool) (permit : Permit) :
    let a := create n alloc permit
    (a.published = some initial ∧ WidthOK n ∧ alloc = true ∧
      (∀ i, i < n → permit i = true) ∧ a.initialized = List.range n ∧
      a.unwound = [] ∧ a.allocd = true ∧ a.freed = false) ∨
    (a.published = none ∧ a.freed = a.allocd ∧ a.unwound = a.initialized.reverse) := by
  unfold create
  dsimp only
  split
  next yes =>
    obtain ⟨lo,hi,bits,mem⟩ := yes
    split
    next all =>
      refine .inl ⟨rfl,⟨lo,hi,bits⟩,mem,?_,congrArg List.range all,rfl,rfl,rfl⟩
      rw [← all]
      exact (initialized_prefix n permit).2.1
    next => exact .inr ⟨rfl,rfl,unwind_order _⟩
  next => exact .inr ⟨rfl,rfl,rfl⟩

theorem startup_success {n : Nat} {p : Permit} (valid : WidthOK n)
    (all : ∀ i, i < n → p i = true) : (create n true p).published = some initial := by
  obtain ⟨le,_,no⟩ := initialized_prefix n p
  have eq : prefixLen p n = n := Nat.le_antisymm le (Nat.le_of_not_lt fun lt =>
    Bool.noConfusion ((no lt).symm.trans (all _ lt)))
  simp [create,valid.1,valid.2.1,valid.2.2,eq]

theorem startup_denied {n j : Nat} {p : Permit} (valid : WidthOK n) (inside : j < n)
    (earlier : ∀ i, i < j → p i = true) (no : p j = false) :
    create n true p = ⟨true,true,List.range j,(List.range j).reverse,none⟩ := by
  obtain ⟨le,ok,fail⟩ := initialized_prefix n p
  have eq : prefixLen p n = j := by
    rcases Nat.lt_trichotomy (prefixLen p n) j with lt | same | gt
    · exact Bool.noConfusion ((fail (by omega)).symm.trans (earlier _ lt))
    · exact same
    · exact Bool.noConfusion (no.symm.trans (ok _ gt))
  simp [create,valid.1,valid.2.1,valid.2.2,eq,Nat.ne_of_lt inside,unwind_order]

theorem startup_skipped (n : Nat) (alloc : Bool) (p : Permit) (skip : ¬ WidthOK n ∨ alloc = false) :
    create n alloc p = ⟨false,false,[],[],none⟩ := by
  unfold create
  apply if_neg
  rintro ⟨lo,hi,bits,yes⟩
  rcases skip with bad | no
  · exact bad ⟨lo,hi,bits⟩
  · exact Bool.noConfusion (no.symm.trans yes)

-- Teardown records a mutex destruction as some i and the final release
-- of the enclosing allocation as none. Each shard is drained first.
inductive Tear : Nat → Tables → Tables → List (Option Nat) → Prop where
  | done (tables : Tables) : Tear 0 tables tables [none]
  | next {i : Nat} {before after : Tables} {t : Obj} {rest : List (Option Nat)}
      (destroy : Destroy (before i) t) (tail : Tear i (set before i t) after rest) :
      Tear (i+1) before after (some i :: rest)

def Close (n : Nat) (s : State) (after : Tables) : Prop :=
  s.quiet ∧ ∃ log, Tear n s.tables after log

private theorem can_tear (n : Nat) (b : Tables) (valid : ∀ i, i < n → Good (b i)) :
    ∃ after log, Tear n b after log := by
  induction n generalizing b with
  | zero => exact ⟨_,_,.done _⟩
  | succ n ih =>
    obtain ⟨t,exec⟩ := exists_destroy (valid n (Nat.lt_succ_self _))
    have rest (i : Nat) (small : i < n) : Good (set b n t i) := by
      simpa [set,Nat.ne_of_lt small] using valid i (by omega)
    obtain ⟨after,log,run⟩ := ih _ rest
    exact ⟨after,_,.next exec run⟩

theorem can_close {n : Nat} {s : State} (h : Safe n s) (quiet : s.quiet) :
    ∃ after, Close n s after := by
  obtain ⟨after,log,run⟩ := can_tear n s.tables (fun i _ => h.good i)
  exact ⟨after,quiet,log,run⟩

theorem tear_order {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) :
    log = (List.range n).reverse.map some ++ [none] := by
  induction run with
  | done => rfl
  | next _ _ ih => simp [List.range_succ,ih]

private theorem tear_frame {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) : ∀ i, n ≤ i → after i = before i := by
  induction run with
  | done => exact fun _ _ => rfl
  | @next n _ _ _ _ _ _ ih =>
    intro i large
    rw [ih i (by omega)]
    exact if_neg (show i ≠ n by omega)

theorem tear_destroy {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) : ∀ i, i < n → Destroy (before i) (after i) := by
  induction run with
  | done => intro i lt; omega
  | @next n b _ t _ exec tail ih =>
    intro i lt
    by_cases same : i = n
    · subst i
      rw [tear_frame tail n (Nat.le_refl _)]
      simpa [set] using exec
    · simpa [set,same] using ih i (by omega)

theorem close_safe {n : Nat} {s : State} {after : Tables} (h : Safe n s) (e : Close n s after) :
    s.quiet ∧ ∀ i, i < n → Drained (after i) ∧
      (after i).issued = (s.tables i).issued ∧ (after i).released = (s.tables i).issued := by
  obtain ⟨quiet,_,run⟩ := e
  exact ⟨quiet,fun i lt => (destroyed (h.good i) (tear_destroy run i lt)).2⟩

theorem close_locks {n : Nat} {s : State} {after : Tables} (e : Close n s after) :
    (∀ i, Free n s i) ∧ Tear n s.tables after ((List.range n).reverse.map some ++ [none]) := by
  obtain ⟨quiet,_,run⟩ := e
  refine ⟨?_,by rw [← tear_order run]; exact run⟩
  intro i a
  have idle := quiet a
  cases phase : s.phase a <;> simp [phase,Phase.inactive,Phase.holds] at idle ⊢

theorem released_once {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) :
    log.Nodup ∧ none ∈ log ∧ (∀ i, some i ∈ log ↔ i < n) := by
  induction run with
  | done => simp
  | @next n _ _ _ _ _ _ ih =>
    obtain ⟨nd,freed,locks⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,List.mem_cons_of_mem _ freed,?_⟩
    · simp [locks]
    · intro i
      simp [locks]
      omega

end CM

namespace CM
open Project

def DrainedMap (n : Nat) (s : State) (after : Tables) : Prop :=
  s.quiet ∧ (∀ i, Free n s i) ∧
  (∀ i, i < n → Drained (after i) ∧
    (after i).issued = (s.tables i).issued ∧ (after i).released = (s.tables i).issued) ∧
  (∀ log, Tear n s.tables after log →
    log.Nodup ∧ none ∈ log ∧ (∀ i, some i ∈ log ↔ i < n))

-- A valid open followed by any finite prefix. No bounds on the number of
-- callers, invocations, overlapping operations, resizes or allocation denials.
def MapGuarantee (n : Nat) : Prop :=
  ∀ es s, History n es s →
    Safe n s ∧ Linearizable (es.filterMap visible) (contents n s.tables) ∧
    (∀ a, es.filterMap (localEvent a) = (s.phase a).events a) ∧
    (∀ a op r t, Step n s (.point a op r) t →
      index n op < n ∧ s.phase a = .locked op ∧ t.phase a = .applied op r ∧
      (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
      (∀ i, i ≠ index n op → t.tables i = s.tables i)) ∧
    (¬ s.quiet → ∀ p : Permit, ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ b, Bounded s b → work s.phase b = work t.phase b + 1) ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op)))) ∧
    (∀ after, Close n s after → DrainedMap n s after) ∧
    ∃ suffix t after, History n (es ++ suffix) t ∧ (∀ e ∈ suffix, Event.internal e) ∧
      Linearizable ((es ++ suffix).filterMap visible) (contents n t.tables) ∧
      Close n t after ∧ DrainedMap n t after

def Certificate : Prop :=
  ∀ n alloc permit, let a := create n alloc permit
    (a.published = none ∧ a.freed = a.allocd ∧ a.unwound = a.initialized.reverse) ∨
    (a.published = some initial ∧ WidthOK n ∧ alloc = true ∧
      (∀ i, i < n → permit i = true) ∧ a.initialized = List.range n ∧
      a.unwound = [] ∧ a.allocd = true ∧ a.freed = false ∧ MapGuarantee n)

theorem drains {n : Nat} {s : State} {after : Tables} (h : Safe n s) (e : Close n s after) :
    DrainedMap n s after :=
  ⟨e.1,(close_locks e).1,(close_safe h e).2,fun _ run => released_once run⟩

theorem guarantee {n : Nat} (width : WidthOK n) : MapGuarantee n := by
  intro es s hist
  have h := safe hist
  refine ⟨h,linearizable hist,per_call hist,fun _ op _ _ step => ⟨routed width.1 op,owner hist step⟩,
    ?_,fun _ close => drains h close,?_⟩
  · intro active p
    obtain ⟨e,t,step,internal,permit⟩ := progress h active p
    exact ⟨e,t,step,internal,fun _ bound => (decreases bound step internal).2,permit⟩
  · obtain ⟨tail,t,last,quiet,inner⟩ := drain hist
    obtain ⟨after,close⟩ := can_close (safe last) quiet
    exact ⟨tail,t,after,last,inner,linearizable last,close,drains (safe last) close⟩

theorem verified : Certificate := by
  intro n alloc permit
  rcases startup_safe n alloc permit with ⟨openOK,width,yes,all,locks,u,a,f⟩|failed
  · exact .inr ⟨openOK,width,yes,all,locks,u,a,f,guarantee width⟩
  · exact .inl failed

end CM

#print axioms CM.empty_good
#print axioms CM.empty_view
#print axioms CM.view_maps
#print axioms CM.view_missing
#print axioms CM.exists_exec
#print axioms CM.refines
#print axioms CM.put_failure
#print axioms CM.exists_destroy
#print axioms CM.destroyed
#print axioms CM.routed
#print axioms CM.start_safe
#print axioms CM.preservation
#print axioms CM.safe
#print axioms CM.serialized
#print axioms CM.per_call
#print axioms CM.linearizable
#print axioms CM.owner
#print axioms CM.protected_table
#print axioms CM.commute
#print axioms CM.overlap
#print axioms CM.failed_point
#print axioms CM.progress
#print axioms CM.finite_ids
#print axioms CM.decreases
#print axioms CM.drain_bound
#print axioms CM.drain
#print axioms CM.size_safe
#print axioms CM.unwind_order
#print axioms CM.initialized_prefix
#print axioms CM.startup_safe
#print axioms CM.startup_success
#print axioms CM.startup_denied
#print axioms CM.startup_skipped
#print axioms CM.can_close
#print axioms CM.tear_order
#print axioms CM.tear_destroy
#print axioms CM.close_safe
#print axioms CM.close_locks
#print axioms CM.released_once
#print axioms CM.drains
#print axioms CM.guarantee
#print axioms CM.verified

namespace Batch

-- Each number is a request slot. Traversing a bucket in input order also
-- preserves program order among all operations on the same key.
def bucket (route : Nat → Nat) (input : List Nat) (i : Nat) : List Nat :=
  input.filter (fun a => route a == i)

def touched (n : Nat) (route : Nat → Nat) (input : List Nat) : List Nat :=
  (List.range n).filter (fun i => !(bucket route input i).isEmpty)

def plan (n : Nat) (route : Nat → Nat) (input : List Nat) : List (List Nat) :=
  (touched n route input).map (bucket route input)

variable {n : Nat} {route : Nat → Nat} {input : List Nat}

theorem mem_bucket {i a : Nat} : a ∈ bucket route input i ↔ a ∈ input ∧ route a = i := by
  simp [bucket]

theorem mem_touched {i : Nat} :
    i ∈ touched n route input ↔ i < n ∧ bucket route input i ≠ [] := by
  simp [touched]

theorem plan_member {g : List Nat} (h : g ∈ plan n route input) :
    g ≠ [] ∧ ∃ i, i < n ∧ g = bucket route input i ∧ ∀ a ∈ g, route a = i := by
  obtain ⟨i,member,rfl⟩ := List.mem_map.mp h
  obtain ⟨lt,nonempty⟩ := mem_touched.mp member
  exact ⟨nonempty,i,lt,rfl,fun _ h => (mem_bucket.mp h).2⟩

theorem plan_sorted (n : Nat) (route : Nat → Nat) (input : List Nat) :
    (plan n route input).Pairwise (fun g h => ∀ a ∈ g, ∀ b ∈ h, route a < route b) := by
  apply List.Pairwise.map _ _ (List.pairwise_lt_range.filter _)
  intro i j lt a ha b hb
  rw [(mem_bucket.mp ha).2,(mem_bucket.mp hb).2]
  exact lt

private theorem bucket_id (route : Nat → Nat) (input : List Nat) (i : Nat) :
    bucket route (bucket route input i) i = bucket route input i :=
  List.filter_eq_self.mpr fun _ h => beq_iff_eq.mpr (mem_bucket.mp h).2

private theorem bucket_other {i j : Nat} (ne : j ≠ i) :
    bucket route (bucket route input j) i = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a h eq
  exact ne ((mem_bucket.mp h).2.symm.trans (beq_iff_eq.mp eq))

private theorem select_one (ids : List Nat) (uniq : ids.Nodup) (i : Nat) :
    bucket route ((ids.map (bucket route input)).flatten) i =
    if i ∈ ids then bucket route input i else [] := by
  induction ids with
  | nil => simp [bucket]
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    rw [List.map_cons,List.flatten_cons]
    have concat (l r) : bucket route (l ++ r) i =
        bucket route l i ++ bucket route r i := List.filter_append _ _
    rw [concat,ih tail]
    by_cases h : j = i
    · subst j
      simp [bucket_id,fresh]
    · simp [bucket_other h,Ne.symm h]

theorem plan_stable (bound : ∀ a ∈ input, route a < n) (i : Nat) :
    bucket route (plan n route input).flatten i = bucket route input i := by
  have uniq : (touched n route input).Nodup := List.nodup_range.filter _
  rw [plan,select_one _ uniq]
  split
  · rfl
  next absent =>
    symm
    apply List.filter_eq_nil_iff.mpr
    intro a present eq
    have same := beq_iff_eq.mp eq
    have member : a ∈ bucket route input i := mem_bucket.mpr ⟨present,same⟩
    exact absent (mem_touched.mpr ⟨same ▸ bound _ present,fun empty =>
      List.not_mem_nil (empty ▸ member)⟩)

theorem plan_perm (bound : ∀ a ∈ input, route a < n) :
    (plan n route input).flatten.Perm input := by
  apply List.perm_iff_count.mpr
  intro a
  have count (xs : List Nat) : (bucket route xs (route a)).count a = xs.count a :=
    List.count_filter (by simp)
  rw [← count,plan_stable bound,count]

private theorem group_count (gs : List (List Nat)) (hne : ∀ g ∈ gs, g ≠ []) :
    gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have pos := List.length_pos_iff.mpr (hne g (by simp))
    have le := ih (fun a h => hne a (by simp [h]))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem plan_length (bound : ∀ a ∈ input, route a < n) :
    (plan n route input).length ≤ n ∧ (plan n route input).length ≤ input.length := by
  constructor
  · rw [plan,List.length_map,touched]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · exact Nat.le_trans (group_count _ (fun _ h => (plan_member h).1))
      (Nat.le_of_eq (plan_perm bound).length_eq)

end Batch
namespace Batch

variable {n count : Nat} {route : Nat → Nat} {input : List Nat}

-- The direct loop has no grouping workspace. It uses the first request's
-- lock for all requests when either count or shard count is one.
theorem fast_lock (bound : ∀ a, a < count → route a < n) (one : count = 1 ∨ n = 1)
    {a : Nat} (ha : a < count) : route a = route 0 ∧ route 0 < n := by
  have := bound a ha
  have := bound 0 (by omega)
  rcases one with h|h
  · have eq : a = 0 := by omega
    exact ⟨congrArg route eq,by omega⟩
  · omega

theorem fast_path (bound : ∀ a ∈ input, route a < n) (present : input ≠ [])
    (one : input.length = 1 ∨ n = 1) : plan n route input = [input] := by
  have ⟨width,size⟩ := plan_length bound
  have perm := (plan_perm bound).length_eq
  cases h : plan n route input with
  | nil =>
    rw [h] at perm
    exact False.elim (present (List.length_eq_zero_iff.mp perm.symm))
  | cons g gs =>
    rw [h,List.length_cons] at width size
    have rest : gs = [] := List.length_eq_zero_iff.mp (by omega)
    subst gs
    obtain ⟨_,i,_,_,same⟩ := plan_member (g := g) (by rw [h]; simp)
    have identity : bucket route g i = g :=
      List.filter_eq_self.mpr fun a ha => beq_iff_eq.mpr (same a ha)
    have stable := plan_stable bound i
    rw [h,List.flatten_cons,List.flatten_nil,List.append_nil,identity] at stable
    have len : g.length = input.length := by simpa [h] using perm
    have sub : bucket route input i = input := by
      apply List.Sublist.eq_of_length
      · exact List.filter_sublist
      · rw [← stable]; exact len
    rw [stable,sub]

-- The C array next is uninitialized until its slot is pushed. The model
-- returns none for a read before initialization or an invalid array index.
-- Heads outside [0,n) are never read in an accepted execution.
structure Links where
  head : Nat → Nat
  next : Nat → Option Nat

def fresh : Links := ⟨fun _ => 64,fun _ => none⟩

def push (n count : Nat) (route : Nat → Nat) (acc : Option Links) (a : Nat) :
    Option Links := do
  let old ← acc
  guard (a < count ∧ a < 64 ∧ route a < n ∧ route a < 256)
  let i := route a
  guard (old.head i < 256)
  return ⟨fun j => if j = i then a else old.head j,
          fun b => if b = a then some (old.head i) else old.next b⟩

def build (n count : Nat) (route : Nat → Nat) (input : List Nat) : Option Links :=
  input.reverse.foldl (push n count route) (some fresh)

-- A valid chain has one sentinel end and a bounded, initialized read at
-- every earlier step. The list records exactly the indices traversed.
inductive Chain (count : Nat) (next : Nat → Option Nat) : Nat → List Nat → Prop where
  | stop : Chain count next 64 []
  | node {a b : Nat} {rest : List Nat} (slot : a < count) (small : a < 64)
      (read : next a = some b) (tail : Chain count next b rest) :
      Chain count next a (a :: rest)

private theorem Chain.frame {next : Nat → Option Nat} {i a x : Nat}
    (h : Chain count next i input) (free : a ∉ input) :
    Chain count (fun j => if j = a then some x else next j) i input := by
  induction h with
  | stop => exact .stop
  | @node j k rest valid small read _ ih =>
    have ne : j ≠ a := by intro eq; apply free; simp [eq]
    exact .node valid small (by simpa [ne] using read) (ih fun dup => free (List.mem_cons_of_mem j dup))

private theorem Chain.byte {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) : i < 256 := by
  cases h with
  | stop => decide
  | node => omega

theorem chains (width : n ≤ 256) (admit : count ≤ 64) (uniq : input.Nodup)
    (inside : ∀ a ∈ input, a < count) (bound : ∀ a ∈ input, route a < n) :
    ∃ b, build n count route input = some b ∧
      ∀ i, i < n → Chain count b.next (b.head i) (bucket route input i) := by
  induction input with
  | nil => exact ⟨fresh,rfl,fun _ _ => .stop⟩
  | cons a tail ih =>
    obtain ⟨free,distinct⟩ := List.nodup_cons.mp uniq
    obtain ⟨old,built,valid⟩ := ih distinct
      (fun x mem => inside x (by simp [mem])) (fun x mem => bound x (by simp [mem]))
    have good := inside a (by simp)
    have group := bound a (by simp)
    have small : a < 64 := by omega
    have idx : route a < 256 := by omega
    have fits := (valid _ group).byte
    let b : Links := ⟨fun j => if j = route a then a else old.head j,
                      fun x => if x = a then some (old.head (route a)) else old.next x⟩
    refine ⟨b,?_,?_⟩
    · have step : build n count route (a :: tail) =
          push n count route (build n count route tail) a := by
        simp [build,List.foldl_append]
      rw [step,built]
      simp [push,good,small,group,idx,fits,b]
      rfl
    · intro i hi
      have prev : Chain count b.next (old.head i) (bucket route tail i) :=
        (valid i hi).frame (a := a) (x := old.head (route a))
          (fun h => free (mem_bucket.mp h).1)
      by_cases eq : route a = i
      · subst i
        have head : b.head (route a) = a := by simp [b]
        have read : b.next a = some (old.head (route a)) := by simp [b]
        rw [head]
        simpa [bucket] using Chain.node good small read prev
      · have head : b.head i = old.head i := by simp [b,Ne.symm eq]
        rw [head]
        simpa [bucket,eq] using prev

-- Following at most count links precludes looping even if a programmer
-- changes the list construction. For the actual algorithm this bound
-- suffices, including a full 64-element chain.
def walk (count : Nat) (next : Nat → Option Nat) : Nat → Nat → Option (List Nat)
  | 0, i => if i = 64 then some [] else none
  | f+1, i =>
    if i = 64 then some []
    else if i < count ∧ i < 64 then do
      let j ← next i
      let rest ← walk count next f j
      return i :: rest
    else none

theorem Chain.walk_exact {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) (fuel : Nat) :
    walk count next fuel i = if input.length ≤ fuel then some input else none := by
  induction h generalizing fuel with
  | stop => cases fuel <;> simp [walk]
  | @node a b rest slot small read _ ih =>
    have ne : a ≠ 64 := by omega
    cases fuel with
    | zero => simp [walk,ne]
    | succ f =>
      simp [walk,ne,slot,small,read,ih]
      split <;> simp

def visit (n count : Nat) (b : Links) : Option (List (List Nat)) :=
  ((List.range n).filter (fun i => b.head i != 64)).mapM
    (fun i => walk count b.next count (b.head i))

private theorem Chain.nonempty {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) : (i != 64) = !input.isEmpty := by
  cases h with
  | stop => rfl
  | node _ small => simp [show _ ≠ 64 from Nat.ne_of_lt small]

private theorem map_checked {f : Nat → Option (List Nat)} {g : Nat → List Nat}
    {ids : List Nat} (h : ∀ i ∈ ids, f i = some (g i)) :
    ids.mapM f = some (ids.map g) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons,h i (by simp),ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem readback {b : Links} (len : input.length ≤ count)
    (ok : ∀ i, i < n → Chain count b.next (b.head i) (bucket route input i)) :
    visit n count b = some (plan n route input) := by
  have same : (List.range n).filter (fun i => b.head i != 64) = touched n route input :=
    List.filter_congr fun i hi => (ok i (List.mem_range.mp hi)).nonempty
  rw [visit,same,plan]
  apply map_checked
  intro i hi
  have fit : (bucket route input i).length ≤ count := Nat.le_trans (List.length_filter_le _ _) len
  exact ((ok i (mem_touched.mp hi).1).walk_exact count).trans (if_pos fit)

-- For empty input the C function bypasses the map entirely. For a single
-- request or shard the grouping workspace is never accessed.
def native (n count : Nat) (route : Nat → Nat) : Option (List (List Nat)) :=
  if count = 0 then some []
  else if count > 64 then none
  else if count = 1 ∨ n = 1 then some [List.range count]
  else if n ≤ 256 then (build n count route (List.range count)).bind (visit n count)
  else none

theorem oversize (large : 64 < count) : native n count route = none := by
  simp [native,large,show count ≠ 0 by omega]

theorem native_plan (width : n ≤ 256) (admit : count ≤ 64)
    (bound : ∀ a, a < count → route a < n) :
    native n count route = some (plan n route (List.range count)) := by
  have slots : ∀ a ∈ List.range count, a < count := fun _ h => List.mem_range.mp h
  have valid : ∀ a ∈ List.range count, route a < n := fun a h => bound a (slots a h)
  unfold native
  split
  next zero =>
    have len := (plan_length valid).2
    rw [List.length_range,zero] at len
    rw [zero,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
  next nonempty =>
    rw [if_neg (by omega : ¬ count > 64)]
    split
    next one =>
      apply congrArg some
      exact (fast_path valid (by simpa using nonempty) (by simpa using one)).symm
    next slow =>
      obtain ⟨b,ok,cert⟩ := chains width admit List.nodup_range slots valid
      rw [ok,Option.bind_some]
      exact readback (by simp) cert


-- The set of acquired locks is represented by a duplicate-free list. Empty
-- buckets take no locks. A repeated key still contributes only one lock.
theorem lock_count (n : Nat) (route : Nat → Nat) (input : List Nat) :
    (plan n route input).length = (touched n route input).length ∧
    (touched n route input).Nodup ∧
    ∀ i, i ∈ touched n route input ↔ i < n ∧ ∃ a ∈ input, route a = i := by
  refine ⟨List.length_map _,List.nodup_range.filter _,fun i => ?_⟩
  rw [mem_touched]
  constructor
  · rintro ⟨lt,nonempty⟩
    have : ∃ a, a ∈ bucket route input i := by
      cases eq : bucket route input i with
      | nil => contradiction
      | cons a xs => exact ⟨a,by simp⟩
    obtain ⟨a,mem⟩ := this
    exact ⟨lt,a,mem_bucket.mp mem⟩
  · rintro ⟨lt,a,mem,same⟩
    have h : a ∈ bucket route input i := mem_bucket.mpr ⟨mem,same⟩
    exact ⟨lt,fun empty => List.not_mem_nil (empty ▸ h)⟩

-- The released API admits only the nine powers of two through 256. Lean's
-- kernel checks this finite classification. The key remains arbitrary.
theorem mask_eq_mod (valid : CM.WidthOK n) (k : Nat) : k &&& (n-1) = k % n := by
  have classify : ∀ i : Fin 257, 0 < i.val → i.val &&& (i.val-1) = 0 →
      ∃ j : Fin 9, i.val = 2 ^ j.val := by decide +kernel
  obtain ⟨pos,le,bits⟩ := valid
  obtain ⟨j,power⟩ := classify ⟨n,by omega⟩ pos bits
  change n = 2 ^ j.val at power
  rw [power]
  exact Nat.and_two_pow_sub_one_eq_mod k _

theorem masked_plan (valid : CM.WidthOK n) (admit : count ≤ 64) (key : Nat → Nat) :
    native n count (fun a => key a &&& (n-1)) =
      some (plan n (fun a => key a % n) (List.range count)) := by
  have same : (fun a => key a &&& (n-1)) = (fun a => key a % n) := by
    funext a
    exact mask_eq_mod valid _
  rw [same]
  exact native_plan valid.2.1 admit (fun _ _ => Nat.mod_lt _ valid.1)

end Batch

namespace Batch
open CM Project

-- Independent caller buffers use disjoint logical addresses. A call ID is
-- fresh for each batch, even when a thread reuses its physical storage.
structure Input where
  size : Nat → Nat
  ops : Nat → Op
  fits : ∀ b, size b ≤ 64
  valid : ∀ id, (ops id).valid

def addr (b i : Nat) := 64*b + i % 64
def routeOf (n : Nat) (d : Input) (b i : Nat) := index n (d.ops (addr b i))
def slots (d : Input) (b : Nat) := List.range (d.size b)
def groups (n : Nat) (d : Input) (b : Nat) := plan n (routeOf n d b) (slots d b)

inductive Kind where
  | start | run | finish
  deriving DecidableEq, Repr

structure Block where
  batch : Nat
  kind : Kind
  ids : List Nat

-- Every run block owns exactly one lock. No scheduler step cuts a block.
-- Invocations and replies use original slot order, including on a miss.
def script (n : Nat) (d : Input) (b : Nat) : List Block :=
  [⟨b,.start,slots d b⟩] ++
    (groups n d b).map (fun g => ⟨b,.run,g⟩) ++ [⟨b,.finish,slots d b⟩]

def Admitted (n : Nat) (d : Input) (sched : List Block) :=
  ∀ b, sched.filter (fun a => a.batch == b) <+: script n d b

def Complete (n : Nat) (d : Input) (sched : List Block) (b : Nat) :=
  sched.filter (fun a => a.batch == b) = script n d b

abbrev Letter := Kind × Nat
def lines (a : Block) : List Letter := a.ids.map fun i => (a.kind,addr a.batch i)
def expand (sched : List Block) := sched.flatMap lines
def focus (id : Nat) (es : List Letter) :=
  (es.filter (fun x => x.2 == id)).map Prod.fst

variable {n : Nat} {d : Input} {b i : Nat} {sched : List Block}

theorem addr_ok (inside : i < d.size b) : addr b i = 64*b + i := by
  have := d.fits b
  simp [addr,Nat.mod_eq_of_lt (show i < 64 by omega)]

theorem addr_batch (b i : Nat) : addr b i / 64 = b := by unfold addr; omega
theorem addr_slot (b i : Nat) : addr b i % 64 = i % 64 := by unfold addr; omega

theorem perm (width : 0 < n) (d : Input) (b : Nat) :
    (groups n d b).flatten.Perm (slots d b) :=
  plan_perm (fun _ _ => routed width _)

theorem stable (width : 0 < n) (d : Input) (b j : Nat) :
    bucket (routeOf n d b) (groups n d b).flatten j =
    bucket (routeOf n d b) (slots d b) j :=
  plan_stable (fun _ _ => routed width _) _

theorem script_ok (n : Nat) (d : Input) (b : Nat) : Admitted n d (script n d b) := by
  intro c
  by_cases same : b = c
  · subst c
    rw [List.filter_eq_self.mpr]
    · exact List.prefix_refl _
    · simp [script]; grind
  · rw [List.filter_eq_nil_iff.mpr]
    · exact List.nil_prefix
    · simp [script,same]; grind

theorem block_ok (ad : Admitted n d sched) {a : Block} (mem : a ∈ sched) :
    (∀ i ∈ a.ids, i < d.size a.batch) ∧
    (a.kind = .run → a.ids ≠ [] ∧
      ∃ j, j < n ∧ ∀ i ∈ a.ids, routeOf n d a.batch i = j) := by
  have h := (ad a.batch).mem (List.mem_filter.mpr ⟨mem,by simp⟩)
  simp only [script,List.mem_append,List.mem_singleton,List.mem_map] at h
  generalize a.batch = b at *
  rcases h with (openCall|⟨g,inPlan,step⟩)|closeCall
  · rw [openCall]; simp [slots]
  · obtain ⟨ne,j,lt,eq,all⟩ := plan_member inPlan
    rw [← step]
    exact ⟨fun i hi => List.mem_range.mp (mem_bucket.mp (eq ▸ hi)).1,fun _ => ⟨ne,j,lt,all⟩⟩
  · rw [closeCall]; simp [slots]

private theorem focus_append (id : Nat) (x y : List Letter) :
    focus id (x ++ y) = focus id x ++ focus id y := by simp [focus]

private theorem project (id : Nat) (xs : List Block) :
    focus id (expand xs) =
      focus id (expand (xs.filter (fun a => a.batch == id/64))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons]
    split
    · simp only [expand,List.flatMap_cons,focus_append] at ih ⊢
      rw [ih]
    next ne =>
      have empty : focus id (lines a) = [] := by
        unfold focus
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro k mem eq
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        have same : addr a.batch i = id := beq_iff_eq.mp eq
        exact ne (beq_iff_eq.mpr (by rw [← same,addr_batch]))
      change focus id (lines a ++ expand xs) = _
      rw [focus_append,empty,List.nil_append,ih]

private theorem focused {xs : List Nat} (id : Nat) (k : Kind) (b : Nat)
    (same : id / 64 = b) (ord : xs.Perm (slots d b)) :
    focus id (lines ⟨b,k,xs⟩) =
      if id % 64 < d.size b then [k] else [] := by
  have unique := ord.nodup_iff.mpr (List.nodup_range)
  have single (i : Nat) (hi : i ∈ xs) : (addr b i == id) = (i == id % 64) := by
    rw [addr_ok (d := d) (b := b) (List.mem_range.mp (ord.mem_iff.mp hi))]
    apply Bool.eq_iff_iff.mpr; simp; omega
  have eq : xs.filter (fun i => addr b i == id) = xs.filter (fun i => i == id % 64) :=
    List.filter_congr (fun i hi => single i hi)
  simp only [focus,lines,List.filter_map,Function.comp_def,List.map_map]
  rw [eq,List.map_const',← List.count_eq_length_filter,unique.count]
  simp only [ord.mem_iff,slots,List.mem_range]
  split <;> rfl

private theorem runs (b : Nat) (gs : List (List Nat)) :
    expand (gs.map (fun g => Block.mk b .run g)) = lines ⟨b,.run,gs.flatten⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [expand,lines] at ih ⊢; exact ih

theorem full_focus (width : 0 < n) (d : Input) (id : Nat) :
    focus id (expand (script n d (id / 64))) =
      if id % 64 < d.size (id / 64) then [.start,.run,.finish] else [] := by
  unfold script
  rw [show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append, show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append,runs]
  rw [focus_append,focus_append]
  simp only [show ∀ a, expand [a] = lines a from fun a => by simp [expand]]
  rw [focused (d:=d) id _ _ rfl (List.Perm.refl _),focused id _ _ rfl (perm width d _),
      focused (d:=d) id _ _ rfl (List.Perm.refl _)]
  split <;> rfl

theorem focus_prefix (width : 0 < n) (ad : Admitted n d sched) (id : Nat) :
    focus id (expand sched) <+: [.start,.run,.finish] := by
  rw [project]
  obtain ⟨tail,h⟩ := ad (id/64)
  have full := full_focus width d id
  rw [← h,show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append,focus_append] at full
  split at full
  · exact ⟨_,full⟩
  · rw [(List.append_eq_nil_iff.mp full).1]; exact List.nil_prefix

theorem complete_slot (width : 0 < n) (done : Complete n d sched b) (hi : i < d.size b) :
    focus (addr b i) (expand sched) = [.start,.run,.finish] := by
  have full := full_focus width d (addr b i)
  have bound := d.fits b
  rw [addr_batch,addr_slot,if_pos (by omega)] at full
  rw [project,addr_batch,done,full]

end Batch

namespace Batch
open CM Project

-- At a group boundary the logical table family is the entire shared state.
-- The result vector is private. Initially it may contain arbitrary values.
abbrev Results := Nat → Reply
def writes (es : List Letter) : List Nat :=
  (es.filter (fun x => decide (x.1 = .run))).map Prod.snd

def eventAt (d : Input) (out : Results) (id : Nat) : Kind → Event
  | .start => .invoke id (d.ops id)
  | .run => .point id (d.ops id) (out id)
  | .finish => .reply id (out id)

def events (d : Input) (out : Results) (es : List Letter) : List Event :=
  es.map fun x => eventAt d out x.2 x.1

theorem local_events (d : Input) (out : Results) (es : List Letter) (id : Nat) :
    (events d out es).filterMap (localEvent id) = (focus id es).map (eventAt d out id) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,i⟩
    by_cases same : i = id
    · subst i
      cases k <;> simp [events,eventAt,localEvent,focus] at ih ⊢ <;> exact ih
    · cases k <;> simp [events,eventAt,localEvent,focus,same,Ne.symm same] at ih ⊢ <;> exact ih

theorem points (d : Input) (out : Results) (es : List Letter) :
    (events d out es).filterMap pointOnly = (writes es).map (fun id => (d.ops id, out id)) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,i⟩
    cases k <;> simp [events,eventAt,pointOnly,writes] at ih ⊢ <;> exact ih

theorem count_writes (es : List Letter) (id : Nat) :
    (writes es).count id = (focus id es).count .run := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,j⟩
    by_cases same : j = id
    · subst j
      cases k <;> simp [writes,focus,List.count_cons] at ih ⊢ <;> exact ih
    · cases k <;> simp [writes,focus,List.count_cons,same] at ih ⊢ <;> exact ih

variable {n : Nat} {d : Input} {sched : List Block}

theorem once (width : 0 < n) (ad : Admitted n d sched) :
    (writes (expand sched)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro id
  rw [count_writes]
  obtain ⟨tail,all⟩ := focus_prefix width ad id
  have e := congrArg (List.count Kind.run) all
  rw [List.count_append] at e
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)

theorem legal (width : 0 < n) (ad : Admitted n d sched) (out : Results) (id : Nat) :
    Legal id ((events d out (expand sched)).filterMap (localEvent id)) := by
  rw [local_events]
  have p := List.prefix_iff_eq_take.mp (focus_prefix width ad id)
  generalize (focus id (expand sched)).length = l at p
  rw [p]
  match l with
  | 0 => exact .absent
  | 1 => exact .pending _
  | 2 => exact .decided _ _
  | m+3 => rw [List.take_of_length_le (by simp)]; exact .finished _ _

theorem returned {b i : Nat} (width : 0 < n) (done : Complete n d sched b)
    (hi : i < d.size b) (out : Results) :
    let id := addr b i
    (writes (expand sched)).count id = 1 ∧
    (events d out (expand sched)).filterMap (localEvent id) =
      [.invoke id (d.ops id),.point id (d.ops id) (out id),.reply id (out id)] := by
  dsimp only
  rw [count_writes,local_events,complete_slot width done hi]
  exact ⟨rfl,rfl⟩

-- The only data transition evaluates an extracted M9 worker. It changes
-- one shard and scatters one reply directly into the original slot.
inductive Run (n : Nat) (d : Input) (p : Nat → Permit) (seed : Results) :
    List Nat → Tables → Results → Prop where
  | start : Run n d p seed [] (fun _ => Obj.empty) seed
  | step {ids : List Nat} {s : Tables} {out : Results} (id : Nat) (r : Reply) (o : Obj)
      (prior : Run n d p seed ids s out)
      (body : Exec (s (index n (d.ops id))) (d.ops id) (p id) r o) :
      Run n d p seed (ids ++ [id]) (CM.set s (index n (d.ops id)) o) (CM.set out id r)

variable {p : Nat → Permit} {seed out : Results} {ids : List Nat} {s : Tables}

theorem good (hist : Run n d p seed ids s out) (i : Nat) : Good (s i) := by
  induction hist generalizing i with
  | start => exact empty_good
  | step id r o prior body ih =>
    unfold CM.set
    split
    · exact (refines (ih _) (d.valid id) body).1
    · exact ih _

theorem extend (hist : Run n d p seed ids s out) (rest : List Nat) :
    ∃ t answers, Run n d p seed (ids ++ rest) t answers := by
  induction rest generalizing ids s out with
  | nil => exact ⟨_,_,by simpa using hist⟩
  | cons id rest ih =>
    obtain ⟨r,o,body⟩ := exists_exec (good hist (index n (d.ops id))) (d.valid id) (p id)
    simpa using ih (hist.step id r o body)

theorem executable (n : Nat) (d : Input) (p : Nat → Permit) (seed : Results) (ids : List Nat) :
    ∃ s out, Run n d p seed ids s out := extend .start ids

theorem untouched (hist : Run n d p seed ids s out) {j : Nat} (skip : j ∉ ids) :
    out j = seed j := by
  induction hist with
  | start => rfl
  | step id r o prior body ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at skip
    simp [CM.set,skip.2,ih skip.1]
private theorem global_effect {b : Tables} {op : Op} {r : Reply} {o : Obj}
    (action : Spec (view (b (index n op))) op r (view o)) :
    Spec (contents n b) op r (contents n (CM.set b (index n op) o)) := by
  have readOnly (same : view o = view (b (index n op))) :
      contents n (CM.set b (index n op) o) = contents n b := by
    funext x
    unfold contents CM.set
    split
    next h => rw [same,h]
    next => rfl
  generalize h : view o = m at action
  cases action with
  | hit seen => rw [readOnly h]; exact .hit seen
  | miss seen => rw [readOnly h]; exact .miss seen
  | failed => rw [readOnly h]; exact .failed
  | @write k v nz =>
    have update : contents n (CM.set b (index n (.put k v)) o) =
        fun x => if x = k then some v else contents n b x := by
      funext x
      by_cases same : x % n = k % n
      · simp only [contents,CM.set,index,Op.key,same,if_true,h]
      · have ne : x ≠ k := by intro eq; exact same (congrArg (· % n) eq)
        simp [contents,CM.set,index,Op.key,same,ne]
    rw [update]
    exact .write nz

-- Later writes cannot change an earlier reply. Therefore even the final
-- result vector explains every earlier point, including repeated keys.
theorem serial (hist : Run n d p seed ids s out) (uniq : ids.Nodup) :
    Serial (ids.map (fun id => (d.ops id,out id))) (contents n s) := by
  induction hist with
  | start => exact .empty
  | @step ids s out id r o earlier body ih =>
    obtain ⟨before,_,sep⟩ := List.nodup_append.mp uniq
    have agree : ids.map (fun j => (d.ops j,CM.set out id r j)) =
        ids.map (fun j => (d.ops j,out j)) :=
      List.map_congr_left (fun j hj => by simp [CM.set,sep j hj id (by simp)])
    rw [List.map_append,agree,List.map_singleton]
    simp only [CM.set,if_true]
    exact .next (ih before) (global_effect (refines (good earlier _) (d.valid id) body).2)

theorem linear (width : 0 < n) (ad : Admitted n d sched)
    (hist : Run n d p seed (writes (expand sched)) s out) :
    Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) := by
  refine ⟨_,rfl,legal width ad out,?_⟩
  rw [points]
  exact serial hist (once width ad)

end Batch

namespace Batch
open CM Project

variable {n : Nat} {d : Input} {p : Nat → Permit} {seed out : Results}
  {ids : List Nat} {s : Tables} {sched : List Block}

-- This property is about the result at its original buffer location. In
-- particular an earlier get cannot be replaced by the last get of the key.
theorem slot_run (hist : Run n d p seed ids s out) {id : Nat} (mem : id ∈ ids) :
    ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
      Spec (view old) (d.ops id) (out id) (view new) := by
  induction hist with
  | start => contradiction
  | step j r o prior body ih =>
    by_cases same : id = j
    · subst j
      have h := good prior (index n (d.ops id))
      obtain ⟨ok,post⟩ := refines h (d.valid id) body
      simp only [CM.set,if_true]
      exact ⟨_,o,h,ok,body,post⟩
    · simp only [CM.set,if_neg same]
      exact ih (by simpa [same] using mem)

theorem write_denied (hist : Run n d p seed ids s out) {id k v : Nat} (mem : id ∈ ids)
    (op : d.ops id = .put k v) (denied : out id = .put false) :
    ∃ old new, Good old ∧ Exec old (.put k v) (p id) (.put false) new ∧
      (k = 0 ∨ (NeedsGrowth old k ∧
        (old.f_cap > 1152921504606846975 ∨ p id 0 = false ∨ p id 1 = false))) ∧
      (new = old ∨ new = rollback old) := by
  obtain ⟨old,new,h,_,e,_⟩ := slot_run hist mem
  have valid := d.valid id
  rw [op,denied] at e
  rw [op] at valid
  exact ⟨old,new,h,e,put_failure h valid e⟩

-- The count of completed slots includes individual denials, since a failed
-- insert still produced a reply. No request causes a batch-wide early exit.
theorem all_results (width : 0 < n) (hist : Run n d p seed (writes (expand sched)) s out)
    {b i : Nat} (done : Complete n d sched b) (inside : i < d.size b) :
    let id := addr b i
    (writes (expand sched)).count id = 1 ∧
      ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
        Spec (view old) (d.ops id) (out id) (view new) := by
  have one := (returned width done inside out).1
  refine ⟨one,slot_run hist ?_⟩
  exact List.count_pos_iff.mp (by rw [one]; decide)

def Quiescent (n : Nat) (d : Input) (sched : List Block) : Prop :=
  ∀ a ∈ sched, Complete n d sched a.batch

-- No client can access a retired handle. The external owner must stop
-- admissions and wait for all calls before invoking this final transition.
def closeState (s : Tables) : State := ⟨s,fun _ => .idle⟩
def Retire (n : Nat) (d : Input) (sched : List Block) (s after : Tables) : Prop :=
  Quiescent n d sched ∧ Close n (closeState s) after

theorem retirement (hist : Run n d p seed (writes (expand sched)) s out) :
    (Quiescent n d sched → ∃ after, Retire n d sched s after) ∧
    ∀ after, Retire n d sched s after → DrainedMap n (closeState s) after := by
  have h : Safe n (closeState s) :=
    ⟨good hist,fun _ => True.intro,fun _ _ _ impossible => False.elim impossible⟩
  refine ⟨?_,fun _ retired => drains h retired.2⟩
  intro done
  obtain ⟨after,closed⟩ := can_close h (fun _ => True.intro)
  exact ⟨after,done,closed⟩

-- Group assembly, scheduler, extracted workers and returned slots in one claim.
def Certificate : Prop :=
  ∀ (n : Nat) (d : Input), WidthOK n →
    (∀ b, native n (d.size b) (fun i => (d.ops (addr b i)).key &&& (n-1)) = some (groups n d b) ∧
      (groups n d b).flatten.Perm (slots d b) ∧
      (∀ j, bucket (routeOf n d b) (groups n d b).flatten j =
        bucket (routeOf n d b) (slots d b) j) ∧
      (groups n d b).length = (touched n (routeOf n d b) (slots d b)).length ∧
      (groups n d b).length ≤ n ∧ (groups n d b).length ≤ d.size b) ∧
    ∀ (sched : List Block) (p : Nat → Permit) (seed : Results), Admitted n d sched →
      let ids := writes (expand sched)
      ids.Nodup ∧ (∃ s out, Run n d p seed ids s out) ∧
      ∀ s out, Run n d p seed ids s out →
        (∀ i, Good (s i)) ∧
        Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) ∧
        (∀ j, j ∉ ids → out j = seed j) ∧
        (∀ b i, Complete n d sched b → i < d.size b →
          let id := addr b i
          ids.count id = 1 ∧
            ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
              Spec (view old) (d.ops id) (out id) (view new)) ∧
        (Quiescent n d sched → ∃ after, Retire n d sched s after) ∧
        ∀ after, Retire n d sched s after → DrainedMap n (closeState s) after

theorem verified : Certificate := by
  intro n d width
  refine ⟨?_,?_⟩
  · intro b
    have lens := plan_length (n:=n) (input:=slots d b) (route:=routeOf n d b)
      (fun i _ => routed width.1 _)
    exact ⟨masked_plan width (d.fits b) (fun i => (d.ops (addr b i)).key),perm width.1 d b,
      stable width.1 d b,(lock_count _ _ _).1,lens.1,by simpa [slots] using lens.2⟩
  · intro sched p seed ad
    refine ⟨once width.1 ad,executable _ _ _ _ _,?_⟩
    intro s out hist
    exact ⟨good hist,linear width.1 ad hist,fun _ miss => untouched hist miss,
      fun _ _ done inside => all_results width.1 hist done inside,retirement hist⟩

end Batch

namespace Batch
open CM Project

-- Fix the allocation choices for each logical request. Delays or reordering
-- of actions on *different* shards do not affect any result buffer.
def target (n : Nat) (d : Input) (i : Nat) := index n (d.ops i)

inductive Cross (n : Nat) (d : Input) : List Nat → List Nat → Prop where
  | unchanged (xs) : Cross n d xs xs
  | adjacent (xs : List Nat) (i j : Nat) (different : target n d i ≠ target n d j) :
      Cross n d ((xs ++ [i]) ++ [j]) ((xs ++ [j]) ++ [i])
  | snoc {xs ys} (earlier : Cross n d xs ys) (i : Nat) :
      Cross n d (xs ++ [i]) (ys ++ [i])
  | trans {xs ys zs} (a : Cross n d xs ys) (b : Cross n d ys zs) :
      Cross n d xs zs

variable {n : Nat} {d : Input} {p : Nat → Permit} {seed out : Results}
  {ids rest : List Nat} {s : Tables}

private theorem peel {j : Nat} (hist : Run n d p seed (ids ++ [j]) s out) :
    ∃ before replies r o, Run n d p seed ids before replies ∧
      Exec (before (target n d j)) (d.ops j) (p j) r o ∧
      s = CM.set before (target n d j) o ∧ out = CM.set replies j r := by
  generalize eq : ids ++ [j] = xs at hist
  cases hist with
  | start => simp at eq
  | @step more st vals k r o prior body =>
    obtain ⟨same,last⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
    have := List.singleton_inj.mp last
    subst k
    subst more
    exact ⟨st,vals,r,o,prior,body,rfl,rfl⟩

private theorem swap_set {α : Type} (a : Nat → α) {i j : Nat} (x y : α) (ne : i ≠ j) :
    CM.set (CM.set a i x) j y = CM.set (CM.set a j y) i x := by
  funext k
  by_cases same : k = i
  · simp [CM.set,same,ne]
  · simp [CM.set,same]

theorem reorder (cross : Cross n d ids rest) (hist : Run n d p seed ids s out) :
    Run n d p seed rest s out := by
  induction cross generalizing s out with
  | unchanged => exact hist
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hist)
  | snoc _ j ih =>
    obtain ⟨_,_,r,o,prev,body,rfl,rfl⟩ := peel hist
    exact (ih prev).step j r o body
  | adjacent xs i j diff =>
    obtain ⟨_,_,w,b,mid,right,rfl,rfl⟩ := peel hist
    obtain ⟨t,out,r,a,prior,left,rfl,rfl⟩ := peel mid
    have ne : i ≠ j := by intro eq; exact diff (congrArg (target n d) eq)
    rw [swap_set _ _ _ diff,swap_set _ _ _ ne]
    have right' : Exec (t (target n d j)) (d.ops j) (p j) w b := by
      simpa only [CM.set,if_neg (Ne.symm diff)] using right
    have second := prior.step j w b right'
    apply second.step i r a
    change Exec (CM.set t (target n d j) b (target n d i)) _ _ _ _
    simpa only [CM.set,if_neg diff] using left

theorem interleaved {sched : List Block} (width : 0 < n) (ad : Admitted n d sched)
    (cross : Cross n d ids (writes (expand sched))) (hist : Run n d p seed ids s out) :
    Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) :=
  linear width ad (reorder cross hist)
end Batch

#print axioms Batch.mem_bucket
#print axioms Batch.mem_touched
#print axioms Batch.plan_member
#print axioms Batch.plan_sorted
#print axioms Batch.plan_stable
#print axioms Batch.plan_perm
#print axioms Batch.plan_length
#print axioms Batch.fast_lock
#print axioms Batch.fast_path
#print axioms Batch.chains
#print axioms Batch.Chain.walk_exact
#print axioms Batch.readback
#print axioms Batch.oversize
#print axioms Batch.native_plan
#print axioms Batch.lock_count
#print axioms Batch.mask_eq_mod
#print axioms Batch.masked_plan
#print axioms Batch.addr_ok
#print axioms Batch.addr_batch
#print axioms Batch.addr_slot
#print axioms Batch.perm
#print axioms Batch.stable
#print axioms Batch.script_ok
#print axioms Batch.block_ok
#print axioms Batch.full_focus
#print axioms Batch.focus_prefix
#print axioms Batch.complete_slot
#print axioms Batch.local_events
#print axioms Batch.points
#print axioms Batch.count_writes
#print axioms Batch.once
#print axioms Batch.legal
#print axioms Batch.returned
#print axioms Batch.good
#print axioms Batch.extend
#print axioms Batch.executable
#print axioms Batch.untouched
#print axioms Batch.serial
#print axioms Batch.linear
#print axioms Batch.slot_run
#print axioms Batch.write_denied
#print axioms Batch.all_results
#print axioms Batch.retirement
#print axioms Batch.verified
#print axioms Batch.reorder
#print axioms Batch.interleaved

namespace Dispatch

structure Policy where
  cap : Nat
  age : Nat
  deriving BEq, DecidableEq, Repr

inductive Trigger where
  | invalid | idle | wait | full | age | drain
  deriving BEq, DecidableEq, Repr

structure Decision where
  take : Nat
  delay : Nat
  trigger : Trigger
  deriving BEq, DecidableEq, Repr

def maxTime : Nat := 2^64 - 1
def Valid (p : Policy) : Prop := 0 < p.cap ∧ p.cap ≤ 64
def deadline (p : Policy) (oldest : Nat) := min (oldest + p.age) maxTime

-- Only the mathematical specification adds the age to the timestamp.
def decidePoll (p : Policy) (ready oldest now : Nat) (drain : Bool) : Decision :=
  if p.cap = 0 ∨ 64 < p.cap then ⟨0,0,.invalid⟩
  else if ready = 0 then ⟨0,0,.idle⟩
  else if now < oldest then ⟨0,0,.invalid⟩
  else if p.cap ≤ ready then ⟨p.cap,0,.full⟩
  else if drain then ⟨ready,0,.drain⟩
  else
    let limit := min p.age (maxTime - oldest)
    let elapsed := now - oldest
    if limit ≤ elapsed then ⟨ready,0,.age⟩
    else ⟨0,limit - elapsed,.wait⟩

-- This second definition performs every comparison and subtraction in UInt64.
-- Only the returned fields are widened to Nat for the specification.
def wordPoll (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  if cap = 0 ∨ 64 < cap then ⟨0,0,.invalid⟩
  else if ready = 0 then ⟨0,0,.idle⟩
  else if now < oldest then ⟨0,0,.invalid⟩
  else if cap ≤ ready then ⟨cap.toNat,0,.full⟩
  else if drain then ⟨ready.toNat,0,.drain⟩
  else
    let room := 18446744073709551615 - oldest
    let limit := if age < room then age else room
    let elapsed := now - oldest
    if limit ≤ elapsed then ⟨ready.toNat,0,.age⟩
    else ⟨0,(limit - elapsed).toNat,.wait⟩

theorem exact_word (cap age ready oldest now : UInt64) (drain : Bool) :
    wordPoll cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  have zero (n : UInt64) : n = 0 ↔ n.toNat = 0 := UInt64.toNat_inj.symm
  have bound : oldest ≤ 18446744073709551615 := by
    rw [UInt64.le_iff_toNat_le]
    have := oldest.toNat_lt
    change oldest.toNat ≤ 18446744073709551615
    omega
  let room := 18446744073709551615 - oldest
  let limit := if age < room then age else room
  have exactRoom : room.toNat = maxTime - oldest.toNat :=
    UInt64.toNat_sub_of_le _ _ bound
  have exactLimit : limit.toNat = min age.toNat (maxTime - oldest.toNat) := by
    unfold limit
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega
  unfold wordPoll decidePoll
  dsimp only
  simp only [zero, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    show (64 : UInt64).toNat = 64 from rfl]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  next later =>
    split
    · rfl
    split
    · rfl
    have clock : oldest ≤ now := UInt64.le_iff_toNat_le.mpr (by omega)
    have elapsed := UInt64.toNat_sub_of_le _ _ clock
    change (if limit.toNat ≤ (now-oldest).toNat then _ else
      (⟨0,(limit - (now-oldest)).toNat,.wait⟩ : Decision)) = _
    rw [elapsed,exactLimit]
    split
    · rfl
    next before =>
      have safe : now - oldest ≤ limit := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ safe,elapsed,exactLimit]

theorem take_le (p : Policy) (ready oldest now : Nat) (drain : Bool) :
    (decidePoll p ready oldest now drain).take ≤ ready ∧
    (decidePoll p ready oldest now drain).take ≤ 64 := by
  unfold decidePoll
  dsimp only
  repeat' split
  all_goals simp only <;> omega

variable {p : Policy} {ready oldest now : Nat} {drain : Bool}

theorem idle (valid : Valid p) :
    decidePoll p 0 oldest now drain = ⟨0,0,.idle⟩ := by
  unfold Valid at valid
  simp [decidePoll,show ¬ (p.cap = 0 ∨ 64 < p.cap) by omega]

theorem invalid_cap (bad : ¬ Valid p) :
    decidePoll p ready oldest now drain = ⟨0,0,.invalid⟩ := by
  unfold Valid at bad
  rw [decidePoll, if_pos (show p.cap = 0 ∨ 64 < p.cap by omega)]

theorem future_head (nonempty : 0 < ready) (backwards : now < oldest) :
    decidePoll p ready oldest now drain = ⟨0,0,.invalid⟩ := by
  simp [decidePoll,Nat.ne_of_gt nonempty,backwards]

-- The decision for a live head is exactly a comparison with the mathematical
-- deadline clipped to the last representable timestamp.
theorem live (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    decidePoll p ready oldest now drain =
      if p.cap ≤ ready then ⟨p.cap,0,.full⟩
      else if drain then ⟨ready,0,.drain⟩
      else if deadline p oldest ≤ now then ⟨ready,0,.age⟩
      else ⟨0,deadline p oldest - now,.wait⟩ := by
  unfold Valid at valid
  have e : min p.age (maxTime - oldest) ≤ now - oldest ↔ deadline p oldest ≤ now := by
    unfold deadline
    omega
  have d : min p.age (maxTime - oldest) - (now - oldest) = deadline p oldest - now := by
    unfold deadline
    omega
  simp only [decidePoll,if_neg (show ¬ (p.cap = 0 ∨ 64 < p.cap) by omega),
    if_neg (Nat.ne_of_gt nonempty),if_neg (Nat.not_lt.mpr clock),e,d]

theorem progress (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (due : p.cap ≤ ready ∨ drain = true ∨ deadline p oldest ≤ now) :
    (decidePoll p ready oldest now drain).take = min p.cap ready ∧
    0 < (decidePoll p ready oldest now drain).take := by
  rw [live valid nonempty clock time]
  split
  next h => exact ⟨(Nat.min_eq_left h).symm,valid.1⟩
  next h =>
    rw [Nat.min_eq_right (by omega : ready ≤ p.cap)]
    split
    · exact ⟨rfl,nonempty⟩
    next open_ =>
      rw [if_pos (due.resolve_left h |>.resolve_left open_)]
      exact ⟨rfl,nonempty⟩

theorem zero_age (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (zero : p.age = 0) :
    (decidePoll p ready oldest now drain).take = min p.cap ready :=
  (progress valid nonempty clock time (.inr (.inr (by unfold deadline; omega)))).1

theorem wait_exact (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    (decidePoll p ready oldest now drain).trigger = .wait ↔
      ready < p.cap ∧ drain = false ∧ now < deadline p oldest := by
  rw [live valid nonempty clock time]
  cases drain <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  all_goals repeat' split
  all_goals simp <;> omega

theorem wake (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait) :
    let d := decidePoll p ready oldest now drain
    d.take = 0 ∧ 0 < d.delay ∧ now + d.delay = deadline p oldest ∧
      now + d.delay ≤ maxTime ∧ now + d.delay ≤ oldest + p.age := by
  obtain ⟨small,open_,early⟩ := (wait_exact valid nonempty clock time).mp wait
  rw [live valid nonempty clock time,if_neg (Nat.not_le.mpr small),open_,if_neg (by decide),
    if_neg (Nat.not_le.mpr early)]
  unfold deadline at *
  dsimp only
  omega

theorem full_first (valid : Valid p) (clock : oldest ≤ now) (time : now ≤ maxTime)
    (full : p.cap ≤ ready) : decidePoll p ready oldest now drain = ⟨p.cap,0,.full⟩ := by
  rw [live valid (Nat.lt_of_lt_of_le valid.1 full) clock time,if_pos full]

theorem drain_progress (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) :
    let d := decidePoll p ready oldest now true
    d.take = min p.cap ready ∧ ready - d.take < ready ∧ d.delay = 0 := by
  obtain ⟨take,pos⟩ := progress (drain:=true) valid nonempty clock time (.inr (.inl rfl))
  dsimp only
  refine ⟨take,by omega,?_⟩
  rw [live valid nonempty clock time]
  split <;> rfl

-- Earlier polls on the same FIFO head cannot restart its timer.
theorem stable_deadline {later more : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (newer : now ≤ later) (time : later ≤ maxTime) (append : ready ≤ more)
    (first : (decidePoll p ready oldest now drain).trigger = .wait)
    (second : (decidePoll p more oldest later closing).trigger = .wait) :
    (decidePoll p more oldest later closing).delay + (later - now) =
      (decidePoll p ready oldest now drain).delay := by
  have t := (wake valid nonempty clock (Nat.le_trans newer time) first).2.2.1
  have s := (wake valid (Nat.lt_of_lt_of_le nonempty append)
    (Nat.le_trans clock newer) time second).2.2.1
  omega

-- If the waiting prefix is still at the head when its timer is served,
-- even a full queue of newer arrivals cannot push that prefix into another
-- batch. Timer lateness and service time are explicit external hypotheses.
theorem wake_serves {later more : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait)
    (append : ready ≤ more)
    (timer : now + (decidePoll p ready oldest now drain).delay ≤ later)
    (bound : later ≤ maxTime) :
    let d := decidePoll p more oldest later closing
    ready ≤ d.take ∧ d.take = min p.cap more ∧ d.delay = 0 := by
  have small := ((wait_exact valid nonempty clock time).mp wait).1
  have due := (wake valid nonempty clock time wait).2.2.1
  have laterClock : oldest ≤ later := by omega
  have age : deadline p oldest ≤ later := by omega
  have morePos := Nat.lt_of_lt_of_le nonempty append
  have take := (progress (drain:=closing) valid morePos laterClock bound (.inr (.inr age))).1
  dsimp only
  refine ⟨by rw [take]; omega,take,?_⟩
  rw [live valid morePos laterClock bound]
  split
  · rfl
  split
  · rfl
  rfl

theorem latency_bound {later more arrival done jitter service : Nat} {closing : Bool}
    (valid : Valid p) (nonempty : 0 < ready) (clock : oldest ≤ now)
    (time : now ≤ maxTime) (wait : (decidePoll p ready oldest now drain).trigger = .wait)
    (append : ready ≤ more)
    (timer : now + (decidePoll p ready oldest now drain).delay ≤ later)
    (bound : later ≤ maxTime)
    (poll : later ≤ now + (decidePoll p ready oldest now drain).delay + jitter)
    (inQueue : oldest ≤ arrival ∧ arrival ≤ now)
    (finish : later ≤ done ∧ done ≤ later + service) :
    ready ≤ (decidePoll p more oldest later closing).take ∧
      done - arrival ≤ p.age + jitter + service := by
  have upper := (wake valid nonempty clock time wait).2.2.2.2
  exact ⟨(wake_serves valid nonempty clock time wait append timer bound).1,by omega⟩

end Dispatch

namespace Dispatch
-- Extracted from the typed Clang AST of decide in runtime/dispatch.c.
def extracted (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  if ((cap = (0 : UInt64)) ∨ ((64 : UInt64) < cap)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (ready = (0 : UInt64)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.idle⟩ else
  if (now < oldest) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (cap ≤ ready) then ⟨cap.toNat,(0 : UInt64).toNat,.full⟩ else
  if drain then ⟨ready.toNat,(0 : UInt64).toNat,.drain⟩ else
  let room := ((18446744073709551615 : UInt64) - oldest)
  let limit := (if (age < room) then age else room)
  let elapsed := (now - oldest)
  if (limit ≤ elapsed) then ⟨ready.toNat,(0 : UInt64).toNat,.age⟩ else
  ⟨(0 : UInt64).toNat,(limit - elapsed).toNat,.wait⟩

theorem extracted_exact (cap age ready oldest now : UInt64) (drain : Bool) :
    extracted cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  exact exact_word cap age ready oldest now drain
end Dispatch

namespace Dispatch
open CM Project

-- Per-owner ordinals distinguish requests even if keys, values and timestamps
-- coincide. "seen" counts arrivals and "head" counts slots already issued.
structure Stream where
  born : Nat → Nat
  op : Nat → Op
  valid : ∀ i, (op i).valid

structure Slice where
  bid : Nat
  first : Nat
  len : Nat

def ordinals (s : Slice) := (List.range s.len).map (fun i => s.first + i)

def amount (p : Policy) (a : Stream) (seen head now : Nat) (closing : Bool) :=
  (decidePoll p (seen - head) (a.born head) now closing).take

-- A zero-take poll is a stuttering step. It cannot advance the cursor,
-- create a call, or modify the birth timestamp at the head.
inductive Trace (p : Policy) (a : Stream) : Nat → Nat → List Slice → Prop
  | start : Trace p a 0 0 []
  | arrive {seen head xs more} (prev : Trace p a seen head xs) (grown : seen ≤ more) :
      Trace p a more head xs
  | send {seen head xs now closing bid}
      (prev : Trace p a seen head xs)
      (fresh : ∀ s ∈ xs, s.bid ≠ bid)
      (time : now ≤ maxTime)
      (arrived : ∀ j, j < seen → a.born j ≤ now)
      (pos : 0 < amount p a seen head now closing) :
      Trace p a seen (head + amount p a seen head now closing)
        (xs ++ [⟨bid,head,amount p a seen head now closing⟩])

variable {p : Policy} {a : Stream} {seen head : Nat} {xs : List Slice}

theorem partition (t : Trace p a seen head xs) :
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    ∀ s ∈ xs, 0 < s.len ∧ s.len ≤ 64 ∧ s.first + s.len ≤ head := by
  induction t with
  | start => simp
  | arrive _ grown ih => exact ⟨Nat.le_trans ih.1 grown,ih.2⟩
  | @send seen head xs now closing bid _ _ _ _ pos ih =>
    have b : amount p a seen head now closing ≤ seen - head ∧
        amount p a seen head now closing ≤ 64 := take_le _ _ _ _ _
    have h := ih.1
    refine ⟨by omega,?_,?_⟩
    · rw [List.flatMap_append,ih.2.1,List.range_add]
      simp [ordinals]
    · intro s mem
      rcases List.mem_append.mp mem with old|last
      · obtain ⟨one,fit,done⟩ := ih.2.2 s old
        exact ⟨one,fit,by omega⟩
      · have e := List.mem_singleton.mp last
        subst s
        exact ⟨pos,b.2,Nat.le_refl _⟩

theorem prefix_once (t : Trace p a seen head xs) (j : Nat) :
    (xs.flatMap ordinals).count j = if j < head then 1 else 0 := by
  rw [(partition t).2.1]
  by_cases h : j < head
  · rw [if_pos h]
    have lo := List.count_pos_iff.mpr (List.mem_range.mpr h)
    have hi := List.nodup_iff_count.mp (List.nodup_range (n:=head)) j
    omega
  · rw [if_neg h]
    exact List.count_eq_zero_of_not_mem (by simpa using h)

theorem locate (t : Trace p a seen head xs) {j : Nat} (done : j < head) :
    ∃ s ∈ xs, ∃ i < s.len, j = s.first + i := by
  have m := List.mem_range.mpr done
  rw [← (partition t).2.1] at m
  obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp m
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp hi
  exact ⟨s,hs,i,List.mem_range.mp mem,eq.symm⟩

private theorem fresh_id (items : List Slice) : ∃ b, ∀ s ∈ items, s.bid ≠ b := by
  suffices ∃ b, ∀ s ∈ items, s.bid < b by
    obtain ⟨b,h⟩ := this
    exact ⟨b,fun s hs => Nat.ne_of_lt (h s hs)⟩
  induction items with
  | nil => exact ⟨0,by simp⟩
  | cons s tail ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+s.bid+1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with same|old
    · subst z; omega
    · have := h z old; omega

-- Stop admissions. At a fixed observation time all pending arrivals are
-- ready. The bound counts successful calls, independent of their durations.
theorem finish {head : Nat} {xs : List Slice} (t : Trace p a seen head xs) (v : Valid p) (now : Nat)
    (time : now ≤ maxTime) (arrived : ∀ j, j < seen → a.born j ≤ now) :
    ∃ extra, Trace p a seen seen (xs ++ extra) ∧ extra.length ≤ seen - head := by
  have h := (partition t).1
  by_cases same : head = seen
  · subst head
    exact ⟨[],by simpa using t,by simp⟩
  have short := drain_progress v (ready:=seen-head) (by omega) (arrived head (by omega)) time
  let len := amount p a seen head now true
  have shrink : seen - head - len < seen - head := short.2.1
  obtain ⟨b,fresh⟩ := fresh_id xs
  have step := Trace.send (closing:=true) t fresh time arrived (show 0 < len by omega)
  obtain ⟨rest,final,small⟩ := finish step v now time arrived
  change rest.length ≤ seen - (head + len) at small
  refine ⟨⟨b,head,len⟩ :: rest,by simpa [len] using final,?_⟩
  rw [List.length_cons]
  omega
termination_by seen - head
decreasing_by
  change seen - (head + len) < seen - head
  omega

-- Other owners may populate unrelated batch IDs in the shared input.
def Linked (a : Stream) (xs : List Slice) (d : Batch.Input) : Prop :=
  ∀ s ∈ xs, d.size s.bid = s.len ∧
    ∀ i < s.len, d.ops (Batch.addr s.bid i) = a.op (s.first + i)

theorem link_exists (t : Trace p a seen head xs) : ∃ d, Linked a xs d := by
  induction t with
  | start => exact ⟨⟨fun _ => 0,a.op,fun _ => by simp,a.valid⟩,by simp [Linked]⟩
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    obtain ⟨d,old⟩ := ih
    let k := amount p a seen head now closing
    have fit : k ≤ 64 := (take_le p (seen-head) (a.born head) now closing).2
    let next : Batch.Input :=
      { size := fun b => if b = bid then k else d.size b
        ops := fun id => if id / 64 = bid then a.op (head + id % 64) else d.ops id
        fits := by intro b; split; exact fit; exact d.fits b
        valid := by intro id; split; apply a.valid; apply d.valid }
    refine ⟨next,?_⟩
    intro s mem
    rcases List.mem_append.mp mem with prev|last
    · have diff := fresh s prev
      simp only [next,Batch.addr_batch,if_neg diff]
      exact old s prev
    · have e := List.mem_singleton.mp last
      subst s
      refine ⟨by simp [next,k],?_⟩
      intro i hi
      have bound : i < k := hi
      simp [next,Batch.addr_batch,Batch.addr_slot,Nat.mod_eq_of_lt (show i < 64 by omega)]

end Dispatch

namespace Dispatch
open CM Project Batch

variable {p : Policy} {a : Stream} {seen head n : Nat} {xs : List Slice}
  {d : Input} {sched : List Block} {permits : Nat → Permit}
  {seed out : Results} {tables : Tables}

-- A constructive schedule witnesses that the bridge to M12 is inhabited.
-- Soundness below permits arbitrary admitted interleavings with other calls.
def sequential (n : Nat) (d : Input) (xs : List Slice) :=
  xs.flatMap fun s => script n d s.bid

private theorem filter_script (n : Nat) (d : Input) (b k : Nat) :
    (script n d b).filter (fun z => z.batch == k) =
    if b = k then script n d b else [] := by
  split
  · apply List.filter_eq_self.mpr
    simp [script]; grind
  · apply List.filter_eq_nil_iff.mpr
    simp [script]; grind

theorem sequential_projection (t : Trace p a seen head xs) (n : Nat) (d : Input) (k : Nat) :
    let items := (sequential n d xs).filter (fun z => z.batch == k)
    ((∃ s ∈ xs, s.bid = k) → items = script n d k) ∧
    ((∀ s ∈ xs, s.bid ≠ k) → items = []) := by
  induction t with
  | start => simp [sequential]
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    simp only [sequential,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,filter_script] at ih ⊢
    by_cases same : bid = k
    · subst k
      rw [if_pos rfl,ih.2 fresh]
      rw [List.nil_append]
      refine ⟨fun _ => rfl,?_⟩
      intro absent
      exact (absent ⟨bid,head,amount p a seen head now closing⟩ (by simp) rfl).elim
    · rw [if_neg same,List.append_nil]
      constructor
      · rintro ⟨s,m,e⟩
        rcases List.mem_append.mp m with old|last
        · exact ih.1 ⟨s,old,e⟩
        · rw [List.mem_singleton.mp last] at e
          exact (same e).elim
      · intro absent
        exact ih.2 (fun s hs => absent s (List.mem_append_left _ hs))

theorem realizable (t : Trace p a seen head xs) (n : Nat) :
    ∃ d, Linked a xs d ∧ Admitted n d (sequential n d xs) ∧
    ∀ s ∈ xs, Complete n d (sequential n d xs) s.bid := by
  obtain ⟨d,ok⟩ := link_exists t
  refine ⟨d,ok,?_,fun s mem => (sequential_projection t n d s.bid).1 ⟨s,mem,rfl⟩⟩
  intro k
  have h := sequential_projection t n d k
  by_cases present : ∃ s ∈ xs, s.bid = k
  · rw [h.1 present]; exact List.prefix_refl _
  · rw [h.2 (fun s hs same => present ⟨s,hs,same⟩)]; exact List.nil_prefix

def ResultsMatch (a : Stream) (head : Nat) (xs : List Slice)
    (sched : List Block) (permits : Nat → Permit) (out : Results) : Prop :=
  ∀ j < head, ∃ s ∈ xs, ∃ i < s.len, j = s.first + i ∧
    let id := addr s.bid i
    (writes (expand sched)).count id = 1 ∧
    ∃ old new, Good old ∧ Good new ∧ Exec old (a.op j) (permits id) (out id) new ∧
      Spec (view old) (a.op j) (out id) (view new)

theorem replies (t : Trace p a seen head xs) (wire : Linked a xs d)
    (width : 0 < n) (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (hist : Run n d permits seed (writes (expand sched)) tables out) :
    ResultsMatch a head xs sched permits out := by
  intro j applied
  obtain ⟨s,mem,i,inside,eq⟩ := locate t applied
  obtain ⟨size,op⟩ := wire s mem
  have item := all_results width hist (done s mem) (i:=i) (by rwa [size])
  dsimp only at item
  rw [op i inside,← eq] at item
  exact ⟨s,mem,i,inside,eq,item⟩

theorem verified (t : Trace p a seen head xs) (width : WidthOK n)
    (wire : Linked a xs d) (ad : Admitted n d sched)
    (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (permits : Nat → Permit) (seed : Results) :
    let ids := writes (expand sched)
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    (∃ s out, Run n d permits seed ids s out) ∧
    ∀ s out, Run n d permits seed ids s out →
      Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) ∧
      ResultsMatch a head xs sched permits out ∧
      (∀ j, j ∉ ids → out j = seed j) ∧
      (Quiescent n d sched → ∃ after, Retire n d sched s after ∧ DrainedMap n (closeState s) after) := by
  obtain ⟨_,runs,sound⟩ := (Batch.verified n d width).2 sched permits seed ad
  refine ⟨(partition t).1,(partition t).2.1,runs,?_⟩
  intro s answers hist
  obtain ⟨_,linearized,unchanged,_,can,drained⟩ := sound s answers hist
  refine ⟨linearized,replies t wire width.1 done hist,unchanged,?_⟩
  intro quiet
  obtain ⟨after,retired⟩ := can quiet
  exact ⟨after,retired,drained after retired⟩

-- A finite, closed input can be completely issued and served. This is an
-- existence result under successful polling, not a fairness assumption.
theorem closed_service (t : Trace p a seen head xs) (valid : Valid p)
    (now : Nat) (time : now ≤ maxTime) (arrived : ∀ i, i < seen → a.born i ≤ now)
    (width : WidthOK n) (permits : Nat → Permit) (seed : Results) :
    ∃ extra d s out, let all := xs ++ extra
      let order := sequential n d all
      Trace p a seen seen all ∧ extra.length ≤ seen - head ∧
      Linked a all d ∧ Admitted n d order ∧
      Run n d permits seed (writes (expand order)) s out ∧
      Linearizable ((events d out (expand order)).filterMap visible) (contents n s) ∧
      ResultsMatch a seen all order permits out := by
  obtain ⟨extra,stopped,bound⟩ := finish t valid now time arrived
  obtain ⟨d,wire,ad,done⟩ := realizable stopped n
  obtain ⟨_,_,⟨s,out,hist⟩,sound⟩ := verified stopped width wire ad done permits seed
  have ok := sound s out hist
  exact ⟨extra,d,s,out,stopped,bound,wire,ad,hist,ok.1,ok.2.1⟩

end Dispatch

#print axioms Dispatch.exact_word
#print axioms Dispatch.take_le
#print axioms Dispatch.idle
#print axioms Dispatch.invalid_cap
#print axioms Dispatch.future_head
#print axioms Dispatch.live
#print axioms Dispatch.progress
#print axioms Dispatch.zero_age
#print axioms Dispatch.wait_exact
#print axioms Dispatch.wake
#print axioms Dispatch.full_first
#print axioms Dispatch.drain_progress
#print axioms Dispatch.stable_deadline
#print axioms Dispatch.wake_serves
#print axioms Dispatch.latency_bound
#print axioms Dispatch.extracted_exact
#print axioms Dispatch.partition
#print axioms Dispatch.prefix_once
#print axioms Dispatch.locate
#print axioms Dispatch.finish
#print axioms Dispatch.link_exists
#print axioms Dispatch.sequential_projection
#print axioms Dispatch.realizable
#print axioms Dispatch.replies
#print axioms Dispatch.verified
#print axioms Dispatch.closed_service

namespace LF
open CM Project CL

-- A reader samples one generation. A key load at distance d observes
-- frame d. The value load on a hit gets a separate, possibly later frame.
-- Values may change arbitrarily between these loads. Once an occupied key
-- is visible it must stay at the same index in all subsequent frames.
structure Frames (f : Nat → Obj) (cap : Nat) : Prop where
  good : ∀ t, Good (f t)
  size : ∀ t, (f t).f_cap = cap
  stable : ∀ t u, t ≤ u → ∀ i, i < cap → (f t).f_keys.buf.data i ≠ 0 →
    (f u).f_keys.buf.data i = (f t).f_keys.buf.data i

def probeLoop (f : Nat → Obj) (cap k fallback : Nat) : Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | fuel+1, d, i =>
    let key := (f d).f_keys.buf.data i
    if key = 0 then some (d,.get false fallback)
    else if key = k then some (d+1,.get true ((f (d+1)).f_values.buf.data i))
    else probeLoop f cap k fallback fuel (d+1) (if i+1 = cap then 0 else i+1)

def probe (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if k = 0 ∨ cap = 0 then some (0,.get false fallback)
  else probeLoop f cap k fallback cap 0 (k % cap)

variable {f : Nat → Obj} {cap k fallback d : Nat}

-- In the changing table, each collision is observed at a different time.
def Skipped (f : Nat → Obj) (cap k d : Nat) : Prop :=
  ∀ e < d, (f e).f_keys.buf.data (slot cap k e) ≠ 0 ∧
    (f e).f_keys.buf.data (slot cap k e) ≠ k

-- Every earlier collision must be present in the same place at distance d.
theorem carry (h : Frames f cap) (bound : d ≤ cap) (passed : Skipped f cap k d) :
    ∀ e < d, (f d).f_keys.buf.data (slot cap k e) ≠ 0 ∧
      (f d).f_keys.buf.data (slot cap k e) ≠ k := by
  intro e he
  have facts := passed e he
  rw [h.stable e d (by omega) _ (slot_lt (by omega)) facts.1]
  exact facts

-- At distance cap, all cap slots would still be occupied by collisions.
-- This contradicts the spare capacity invariant in the last frame.
theorem probe_room (h : Frames f cap) (nz : cap ≠ 0) (bound : d ≤ cap)
    (passed : Skipped f cap k d) : d < cap := by
  apply Classical.byContradiction
  intro stuck
  have same : d = cap := by omega
  subst d
  have size := (h.good cap).2.1.trans (h.size cap)
  have nonempty : (f cap).f_cap ≠ 0 := by rwa [h.size]
  obtain ⟨i,⟨e,he,eq,_⟩,hit⟩ := exists_stop k (space (h.good cap) nonempty)
  rw [size] at he eq
  rw [eq] at hit
  have facts := carry h (Nat.le_refl _) passed e he
  exact hit.elim facts.1 facts.2

-- This covers key loads, the later value load and the increment before
-- wraparound. The terminal probe never has to advance past the last slot.
theorem probe_bounds (h : Frames f cap) (k : Nat) (within : d < cap) :
    slot cap k d < (f d).f_keys.buf.size ∧
    slot cap k d < (f (d+1)).f_values.buf.size ∧
    slot cap k d + 1 ≤ maxWord := by
  have keyLen := (h.good d).2.1.trans (h.size d)
  have valLen := (h.good (d+1)).2.2.1.trans (h.size (d+1))
  have index := slot_lt (k:=k) within
  have wide := (h.good d).1.2.2.1
  rw [h.size] at wide
  omega

-- Observed records the whole history of probes and the precise terminal
-- sample. A miss performs no value load. A hit performs exactly one.
inductive Observed (f : Nat → Obj) (cap k fallback : Nat) : Nat → Reply → Prop
  | early (skip : k = 0 ∨ cap = 0) : Observed f cap k fallback 0 (.get false fallback)
  | miss {d} (nz : k ≠ 0) (bound : d < cap) (prior : Skipped f cap k d)
      (vacant : (f d).f_keys.buf.data (slot cap k d) = 0) :
      Observed f cap k fallback d (.get false fallback)
  | hit {d} (nz : k ≠ 0) (bound : d < cap) (prior : Skipped f cap k d)
      (key : (f d).f_keys.buf.data (slot cap k d) = k) :
      Observed f cap k fallback (d+1) (.get true ((f (d+1)).f_values.buf.data (slot cap k d)))

theorem probe_loop (h : Frames f cap) (nz : cap ≠ 0) (hk : k ≠ 0) (fallback fuel : Nat)
    (remaining : d + fuel = cap) (prior : Skipped f cap k d) :
    ∃ t r, probeLoop f cap k fallback fuel d (slot cap k d) = some (t,r) ∧
      Observed f cap k fallback t r := by
  induction fuel generalizing d with
  | zero =>
    have := probe_room h nz (by omega) prior
    omega
  | succ fuel ih =>
    have bound : d < cap := by omega
    rw [probeLoop]
    by_cases empty : (f d).f_keys.buf.data (slot cap k d) = 0
    · exact ⟨_,_,if_pos empty,.miss hk bound prior empty⟩
    simp only [if_neg empty]
    by_cases key : (f d).f_keys.buf.data (slot cap k d) = k
    · exact ⟨_,_,if_pos key,.hit hk bound prior key⟩
    rw [if_neg key]
    have more : Skipped f cap k (d+1) := by
      intro e he
      by_cases eq : e = d
      · subst e
        exact ⟨empty,key⟩
      exact prior e (by omega)
    have room := probe_room h nz (by omega) more
    have step := ih (d:=d+1) (by omega) more
    rw [slot_next room] at step
    exact step

theorem probe_observed (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, probe f cap k fallback = some (t,r) ∧ Observed f cap k fallback t r := by
  by_cases skip : k = 0 ∨ cap = 0
  · exact ⟨_,_,if_pos skip,.early skip⟩
  have nz : cap ≠ 0 := fun eq => skip (.inr eq)
  have hk : k ≠ 0 := fun eq => skip (.inl eq)
  have start : slot cap k 0 = k % cap := by
    simp [slot, Nat.mod_lt k (by omega : 0 < cap)]
  rw [probe,if_neg skip,← start]
  exact probe_loop h nz hk fallback cap (by omega) (by simp [Skipped])

theorem observed_spec {t : Nat} {r : Reply} (h : Frames f cap)
    (obs : Observed f cap k fallback t r) :
    t ≤ cap ∧ Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  cases obs with
  | early skip =>
    refine ⟨Nat.zero_le _,.miss ((view_missing (h.good 0) k).mpr ?_)⟩
    rintro _ ⟨nz,i,bound,_⟩
    rw [h.size] at bound
    omega
  | miss nz bound prior vacant =>
    refine ⟨Nat.le_of_lt bound,.miss ((view_missing (h.good t) k).mpr ?_)⟩
    apply absent (h.good t) nz _ vacant
    refine ⟨?_,Or.inl vacant⟩
    have size := (h.good t).2.1.trans (h.size t)
    unfold Scanned
    rw [size]
    exact ⟨t,bound,rfl,carry h (Nat.le_of_lt bound) prior⟩
  | @hit d nz bound prior key =>
    refine ⟨bound,.hit ((view_maps (h.good (d+1)) k _).mpr ?_)⟩
    have index := slot_lt (k:=k) bound
    have preserved := h.stable d (d+1) (by omega) _ index (by rw [key]; exact nz)
    exact ⟨nz,slot cap k d,by rwa [h.size],preserved.trans key,rfl⟩

theorem probe_total (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, probe f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  obtain ⟨t,r,run,obs⟩ := probe_observed h k fallback
  exact ⟨t,r,run,observed_spec h obs⟩

theorem probe_sound {t : Nat} {r : Reply}
    (h : Frames f cap) (run : probe f cap k fallback = some (t,r)) :
    t ≤ cap ∧ Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  obtain ⟨_,_,result,sound⟩ := probe_total h k fallback
  rw [run] at result
  cases result
  exact sound

end LF

namespace LF
open CM Project CL

-- Extracted from select_shard, cm_get and read_slot. The caller supplies
-- the frames of the generation captured by the one SC root load. A null
-- root is represented by capacity zero. A hit samples a later value frame.
def extractedRoute (n k : Nat) : Nat := k &&& (n-1)

theorem extracted_route (n k : Nat) (valid : WidthOK n) :
    extractedRoute n k = k % n := Batch.mask_eq_mod valid k

-- A distinct exhaustion marker lets us prove the defensive return unreachable.
def extractedLoop (f : Nat → Obj) (cap k fallback : Nat) :
    Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | left+1, d, i =>
    let seen := (f d).f_keys.buf.data i
    if seen = 0 then some (d,.get false fallback)
    else if seen = k then some (d+1,.get true ((f (d+1)).f_values.buf.data i))
    else extractedLoop f cap k fallback left (d+1) (if i+1 = cap then 0 else i+1)

def extracted (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if k = 0 then some (0,.get false fallback)
  else if cap = 0 ∨ k = 0 then some (0,.get false fallback)
  else extractedLoop f cap k fallback cap 0 (k % cap)

def extractedReply (f : Nat → Obj) (cap k fallback : Nat) : Reply :=
  match extracted f cap k fallback with
  | some (_,r) => r
  | none => .get false fallback

private theorem extracted_loop_eq (f : Nat → Obj) (cap k fallback left d i : Nat) :
    extractedLoop f cap k fallback left d i = probeLoop f cap k fallback left d i := by
  induction left generalizing d i with
  | zero => rfl
  | succ _ ih => simp only [extractedLoop,probeLoop,ih]

theorem extracted_eq (f : Nat → Obj) (cap k fallback : Nat) :
    extracted f cap k fallback = probe f cap k fallback := by
  by_cases zero : k = 0 <;> simp [extracted,probe,zero,extracted_loop_eq]

theorem extracted_total {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, extracted f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  rw [extracted_eq]
  exact probe_total h k fallback

theorem extracted_reply {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t ≤ cap, Spec (view (f t)) (.get k fallback) (extractedReply f cap k fallback) (view (f t)) := by
  obtain ⟨t,r,run,le,post⟩ := extracted_total h k fallback
  exact ⟨t,le,by simpa [extractedReply,run] using post⟩

end LF

namespace LF.Life
open CL Project

-- One shard. IDs are fresh ghost allocation events, never machine addresses.
-- The first live generation is current. Its older links are the rest of live.
structure Gen where
  id : Nat
  cap : Nat

def current : List Gen → Nat
  | [] => 0
  | g :: _ => g.cap

def slots : List Gen → Nat
  | [] => 0
  | g :: tail => g.cap + slots tail

-- The header and each cell occupy exactly sixteen bytes on the target ABI.
def bytes (gs : List Gen) := 16 * (gs.length + slots gs)
def maxCap := (maxWord - 16) / 16
def guardCap := (maxCap - 1) / 2

theorem growth_safe {n : Nat} (allowed : n ≤ guardCap) :
    n * 2 ≤ maxWord ∧ n * 2 + 1 ≤ maxWord ∧
    0 < nextSize n ∧ nextSize n ≤ maxCap ∧
    16 * nextSize n ≤ maxWord ∧ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord at *
  unfold nextSize
  split <;> omega

theorem guard_exact (n : Nat) :
    n ≤ guardCap ↔ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord nextSize
  split <;> omega

inductive Chain : List Gen → Prop
  | empty : Chain []
  | single {g} (positive : 0 < g.cap) (safe : g.cap ≤ maxCap) : Chain [g]
  | more {g h tail} (prior : Chain (h :: tail))
      (twice : g.cap = h.cap * 2 + 1) (safe : g.cap ≤ maxCap) : Chain (g :: h :: tail)

theorem geometric {gs} (chain : Chain gs) :
    gs = [] ∨ (0 < current gs ∧ current gs ≤ maxCap ∧
      slots gs < 2 * current gs ∧ bytes gs < 2 * (16 + 16 * current gs)) := by
  induction chain with
  | empty => exact .inl rfl
  | single pos safe =>
    right
    simp only [current,slots,bytes,List.length_cons,List.length_nil]
    omega
  | more prior twice safe ih =>
    right
    rcases ih with no|good
    · contradiction
    simp only [current,slots,bytes,List.length_cons] at good ⊢
    omega

theorem safe_blocks {gs} (chain : Chain gs) :
    ∀ g ∈ gs, 0 < g.cap ∧ 16 + 16 * g.cap ≤ maxWord := by
  suffices ∀ g ∈ gs, 0 < g.cap ∧ g.cap ≤ maxCap by
    intro g mem
    obtain ⟨pos,h⟩ := this g mem
    unfold maxCap maxWord at *
    omega
  induction chain with
  | empty => simp
  | single pos safe => simp [pos,safe]
  | more prior twice safe ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨by omega,safe⟩
    · exact ih g old

-- The activity count records outstanding calls in the model. It is not a
-- shared counter on the C read path. The owner supplies the quiet barrier.
structure State where
  issued : Nat
  live : List Gen
  freed : List Nat
  active : Nat
  closed : Bool

def start : State := ⟨0,[],[],0,false⟩
def publish (s : State) : State :=
  {s with issued := s.issued + 1, live := ⟨s.issued,nextSize (current s.live)⟩ :: s.live}
def attempt (s : State) (allocation : Bool) : State :=
  if current s.live ≤ guardCap ∧ allocation = true then publish s else s

def reclaim (s : State) : State :=
  {s with live := s.live.take 1, freed := (s.live.drop 1).map Gen.id ++ s.freed}
def destroy (s : State) : State :=
  {s with live := [], freed := s.live.map Gen.id ++ s.freed, closed := true}

-- Growth is committed at publication after initialization and copying.
-- A denied allocation or a write without growth changes no lifetime state.
inductive Step (s : State) : State → Prop
  | enter (open_ : s.closed = false) : Step s {s with active := s.active+1}
  | leave (busy : 0 < s.active) : Step s {s with active := s.active-1}
  | unchanged (open_ : s.closed = false) : Step s s
  | grow (open_ : s.closed = false) (guard : current s.live ≤ guardCap) :
      Step s (publish s)
  | collect (open_ : s.closed = false) (quiet : s.active = 0) : Step s (reclaim s)
  | close (open_ : s.closed = false) (quiet : s.active = 0) : Step s (destroy s)

inductive Reached : State → Prop
  | initial : Reached start
  | step {s t} (prior : Reached s) (action : Step s t) : Reached t

def Accounted (s : State) :=
  s.live.map Gen.id ++ s.freed = (List.range s.issued).reverse

variable {s t : State}

theorem attempt_step (open_ : s.closed = false) (allocation : Bool) :
    Step s (attempt s allocation) := by
  unfold attempt
  split
  · rename_i h
    exact .grow open_ h.1
  · exact .unchanged open_

theorem denied (s : State) (allocation : Bool)
    (refusal : guardCap < current s.live ∨ allocation = false) :
    attempt s allocation = s := by
  unfold attempt
  rw [if_neg]
  rintro ⟨h,yes⟩
  rcases refusal with overflow|no
  · omega
  · simp [no] at yes

theorem accounted (h : Reached s) : Accounted s := by
  induction h with
  | initial => rfl
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow =>
      simp only [Accounted,publish,List.range_succ,List.map_cons,List.cons_append,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at ih ⊢
      rw [ih]
    | collect =>
      unfold Accounted reclaim
      dsimp only
      rw [← List.append_assoc,← List.map_append,List.take_append_drop]
      exact ih
    | close => simpa [Accounted,destroy] using ih

theorem chain (h : Reached s) : Chain s.live := by
  induction h with
  | initial => exact .empty
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow _ guard =>
      obtain ⟨_,_,pos,safe,_⟩ := growth_safe guard
      simp only [publish]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .single pos safe
      | cons g rest =>
        have nz : g.cap ≠ 0 := by
          have bound := geometric ih
          simp only [current] at bound
          rcases bound with no|some
          · contradiction
          · exact Nat.ne_of_gt some.1
        exact .more ih (by simp [current,nextSize,nz]) safe
    | collect =>
      simp only [reclaim]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .empty
      | cons g rest =>
        rcases geometric ih with no | ⟨pos,safe,_⟩
        · contradiction
        · exact .single pos safe
    | close => exact .empty

theorem exact_id (h : Reached s) (id : Nat) :
    (s.live.map Gen.id).count id + s.freed.count id = if id < s.issued then 1 else 0 := by
  rw [← List.count_append,accounted h,List.count_reverse]
  by_cases allocated : id < s.issued
  · rw [if_pos allocated]
    have low := List.count_pos_iff.mpr (List.mem_range.mpr allocated)
    have high := List.nodup_iff_count.mp (List.nodup_range (n:=s.issued)) id
    omega
  · rw [if_neg allocated]
    exact List.count_eq_zero_of_not_mem (by simpa using allocated)

theorem balance (h : Reached s) : s.live.length + s.freed.length = s.issued := by
  simpa using congrArg List.length (accounted h)

theorem protected_step (a : Step s t) (busy : 0 < s.active) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  cases a with
  | enter | leave | unchanged => exact ⟨rfl,fun _ mem => mem⟩
  | grow => exact ⟨rfl,fun _ mem => List.mem_cons_of_mem _ mem⟩
  | collect _ quiet | close _ quiet => omega

-- Every intermediate state is busy, including the state before a reader's
-- final leave. The loop may contain any number of completed resizes.
inductive Busy : State → State → Prop
  | refl (s : State) : Busy s s
  | next {s t u} (span : Busy s t) (busy : 0 < t.active) (action : Step t u) : Busy s u

theorem retained (span : Busy s t) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  induction span with
  | refl => exact ⟨rfl,fun _ mem => mem⟩
  | next _ busy action ih =>
    obtain ⟨same,keep⟩ := protected_step action busy
    exact ⟨same.trans ih.1,fun g mem => keep g (ih.2 g mem)⟩

theorem collect_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (reclaim s) ∧ current (reclaim s).live = current s.live ∧
    (reclaim s).live = s.live.take 1 ∧
    (reclaim s).freed.length = s.live.length - 1 + s.freed.length ∧
    reclaim (reclaim s) = reclaim s := by
  refine ⟨.step h (.collect open_ quiet),?_,rfl,?_,?_⟩
  · simp only [reclaim]
    cases s.live <;> rfl
  · simp [reclaim]
  · simp only [reclaim]
    cases s.live <;> simp

theorem retired (h : Reached s) (closed : s.closed = true) :
    s.active = 0 ∧ s.live = [] ∧ ¬ ∃ t, Step s t := by
  have done : s.active = 0 ∧ s.live = [] := by
    induction h with
    | initial => contradiction
    | step _ action ih =>
      cases action with
      | leave busy =>
        have := (ih closed).1
        omega
      | close _ quiet => exact ⟨quiet,rfl⟩
      | enter o | unchanged o | grow o _ | collect o _ =>
        simp [publish,reclaim,o] at closed
  refine ⟨done.1,done.2,?_⟩
  rintro ⟨t,a⟩
  cases a with
  | leave busy => have := done.1; omega
  | enter o | unchanged o | grow o _ | collect o _ | close o _ => simp [o] at closed

theorem close_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (destroy s) ∧ (destroy s).live = [] ∧
    (destroy s).freed.length = s.issued ∧
    ∀ id < s.issued, (destroy s).freed.count id = 1 := by
  have final : Reached (destroy s) := .step h (.close open_ quiet)
  refine ⟨final,rfl,by simpa [destroy] using balance h,?_⟩
  intro id exists_
  simpa [destroy,exists_] using exact_id final id

end LF.Life

namespace LF
open CM Project CL

-- Good describes the logical arrays visible through the root. Unpublished
-- values at empty slots are invisible to a reader. M9's allocation counters
-- belong to that logical table; physical generations have separate lifetimes.
def maxOld : Nat := ((maxWord - 16) / 16 - 1) / 2

-- M16 may need a reservation while the old table still has room.
-- Cutover admits a different collision layout from the original bulk
-- rehash. Inc.finish proves the new layout by prefix migration.
inductive Publish (o : Obj) (k v : Nat) (grant : Bool) : Bool → Obj → Prop
  | zero (bad : k = 0) : Publish o k v grant false o
  | denied (need : Missing o k) (fail : maxOld < o.f_cap ∨ grant = false) :
      Publish o k v grant false o
  | store {i} (nz : k ≠ 0) (stop : Stop o.f_keys.buf k i)
      (room : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap / 2) :
      Publish o k v grant true (F_table_put.wrote o i k v)
  | grow {t} (nz : k ≠ 0) (need : NeedsGrowth o k) (limit : o.f_cap ≤ maxOld)
      (granted : grant = true)
      (migration : Good t ∧ Updated o t k v)
      (size : t.f_cap = nextSize o.f_cap) : Publish o k v grant true t

structure Advance (o t : Obj) : Prop where
  larger : o.f_cap ≤ t.f_cap
  kept : t.f_cap = o.f_cap → ∀ i, i < o.f_cap → o.f_keys.buf.data i ≠ 0 →
    t.f_keys.buf.data i = o.f_keys.buf.data i

variable {o t u : Obj} {k v : Nat} {grant ok : Bool}

theorem stationary (o : Obj) : Advance o o := ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩

theorem advance_trans (a : Advance o t) (b : Advance t u) : Advance o u := by
  have ot := a.larger
  have tu := b.larger
  refine ⟨Nat.le_trans ot tu,?_⟩
  intro eq i hi nz
  have same := a.kept (by omega) i hi nz
  exact (b.kept (by omega) i (by omega) (same.symm ▸ nz : t.f_keys.buf.data i ≠ 0)).trans same

theorem alloc_limit (cap : Nat) :
    cap ≤ maxOld ↔ 16 + 16 * nextSize cap ≤ maxWord := by
  unfold maxOld nextSize maxWord
  split <;> omega

theorem publish_possible (h : Good o) (valid : (Op.put k v).valid) (allow : Bool) :
    ∃ result next, Publish o k v allow result next := by
  by_cases zero : k = 0
  · exact ⟨_,_,.zero zero⟩
  by_cases need : NeedsGrowth o k
  · by_cases limit : o.f_cap ≤ maxOld
    · cases allow with
      | false => exact ⟨_,_,.denied need.1 (.inr rfl)⟩
      | true =>
        have small : o.f_cap ≤ 1152921504606846975 :=
          Nat.le_trans limit (show maxOld ≤ 1152921504606846975 by decide)
        obtain ⟨f,u,r,_,good,post⟩ := checked_table_put ⟨o,k,v⟩ (fun _ => true) ⟨h,valid⟩
        simp only [F_table_put.post,if_neg zero,if_pos need,Nat.not_lt.mpr small,
          Bool.true_eq_false,or_self,if_false,if_true] at post
        have yes : r = true := post.1
        subst r
        exact ⟨_,_,.grow zero need limit rfl ⟨good,post.2.1⟩ post.2.2.1⟩
    · exact ⟨_,_,.denied need.1 (.inl (Nat.lt_of_not_le limit))⟩
  · have nz : o.f_cap ≠ 0 := by
      intro empty
      apply need
      refine ⟨?_,by simp [empty]⟩
      rintro _ ⟨_,i,hi,_⟩
      omega
    obtain ⟨i,stop⟩ := exists_stop k (space h nz)
    refine ⟨_,_,.store zero stop ?_⟩
    intro miss
    exact Nat.lt_of_not_ge (fun full => need ⟨absent h zero stop miss,full⟩)

private theorem view_change (h : Good o) (ht : Good t) (changed : Updated o t k v) :
    view t = fun x => if x = k then some v else view o x := by
  funext x
  by_cases same : x = k
  · subst x
    exact ((view_maps ht k v).mpr ((changed k v).mpr (.inl ⟨rfl,rfl⟩))).trans (if_pos rfl).symm
  rw [if_neg same]
  cases old : view o x with
  | none =>
    apply (view_missing ht _).mpr
    intro y mem
    rcases (changed x y).mp mem with yes|no
    · exact same yes.1
    · exact (view_missing h x).mp old y no.2
  | some y => exact (view_maps ht x y).mpr ((changed x y).mpr (.inr ⟨same,(view_maps h x y).mp old⟩))

theorem publish_sound (h : Good o) (valid : (Op.put k v).valid) (pub : Publish o k v grant ok t) :
    Good t ∧ Advance o t ∧ Spec (view o) (.put k v) (.put ok) (view t) := by
  cases pub with
  | zero _ | denied _ _ => exact ⟨h,stationary o,.failed⟩
  | @store i nz stop room =>
    obtain ⟨good,updated⟩ := F_table_put.written h nz valid.1 valid.2 stop room
    refine ⟨good,⟨Nat.le_refl _,?_⟩,?_⟩
    · intro _ j _ occupied
      change (o.f_keys.buf.put i k).data j = o.f_keys.buf.data j
      by_cases same : j = i
      · subst j
        rw [Buf.put_same]
        exact (stop.2.resolve_left occupied).symm
      · simp [Buf.put,same]
    · rw [view_change h good updated]
      exact .write nz
  | grow nz _ _ _ migration size =>
    obtain ⟨good,change⟩ := migration
    have step : Spec (view o) (.put k v) (.put true) (view t) := by
      rw [view_change h good change]
      exact .write nz
    have strict : o.f_cap < t.f_cap := by rw [size]; unfold nextSize; split <;> omega
    exact ⟨good,⟨Nat.le_of_lt strict,fun eq => by omega⟩,step⟩

-- The shared state changes at a value overwrite, key publication or root
-- publication. All other instructions, including a paused writer, stutter.
inductive Tick (n : Nat) (before : Tables) : Option (Op × Reply) → Tables → Prop
  | idle : Tick n before none before
  | write {k v ok allow after} (valid : (Op.put k v).valid)
      (pub : Publish (before (k % n)) k v allow ok after) :
      Tick n before (some (.put k v,.put ok)) (CM.set before (k % n) after)

variable {n : Nat} {before after : Tables} {item : Option (Op × Reply)}

theorem tick_sound (good : ∀ i, Good (before i)) (step : Tick n before item after) :
    (∀ i, Good (after i) ∧ Advance (before i) (after i)) ∧
    match item with
    | none => contents n before = contents n after
    | some (op,r) => Spec (contents n before) op r (contents n after) := by
  cases step with
  | idle => exact ⟨fun i => ⟨good i,stationary _⟩,rfl⟩
  | @write k v ok grant obj valid pub =>
    obtain ⟨g,m,spec⟩ := publish_sound (good _) valid pub
    constructor
    · intro i
      by_cases same : i = k % n
      · subst i; simpa [CM.set] using And.intro g m
      · simp [CM.set,same,good,stationary]
    · generalize eq : view obj = z at spec
      cases spec with
      | failed =>
        have same : contents n (CM.set before (k%n) obj) = contents n before := by
          funext x
          unfold contents CM.set
          split
          next h => rw [eq,h]
          next => rfl
        rw [same]
        exact .failed
      | write nz =>
        have e : contents n (CM.set before (k%n) obj) =
            fun x => if x = k then some v else contents n before x := by
          funext x
          by_cases same : x%n = k%n
          · simp [contents,CM.set,same,eq]
          · have ne : x ≠ k := fun h => same (congrArg (· % n) h)
            simp [contents,CM.set,same,ne]
        rw [e]
        exact .write nz

end LF

namespace LF
open CM Project CL

-- A cut counts shared commit steps. Each step is either a single writer
-- publication or a stutter. There is no bound on writer steps between
-- two successive loads by a reader.
structure World (n : Nat) where
  tables : Nat → Tables
  op : Nat → Option (Op × Reply)
  init : tables 0 = fun _ => Obj.empty
  step : ∀ j, Tick n (tables j) (op j) (tables (j+1))

namespace World
variable {n : Nat} (w : World n)

def state (t : Nat) := contents n (w.tables t)

theorem sound (t i : Nat) : Good (w.tables t i) := by
  induction t generalizing i with
  | zero => rw [w.init]; exact empty_good
  | succ t ih => exact ((tick_sound ih (w.step t)).1 i).1

theorem advances (i : Nat) {t u : Nat} (le : t ≤ u) :
    Advance (w.tables t i) (w.tables u i) := by
  induction le with
  | refl => exact stationary _
  | @step u _ ih =>
    exact advance_trans ih (((tick_sound (w.sound u) (w.step u)).1 i).2)

def cap (i t : Nat) := (w.tables t i).f_cap

-- A reader captured shard i's root at cut start. For each subsequent
-- observation, use the active state up to the first replacement, then
-- retain the final state of that generation forever. Capacity distinguishes
-- generations because growth is strict and no live root ever shrinks.
def stamp (i start : Nat) : Nat → Nat
  | 0 => start
  | d+1 => if w.cap i (start+d+1) = w.cap i start then start+d+1 else stamp i start d

theorem stamp_range (i start d : Nat) :
    start ≤ w.stamp i start d ∧ w.stamp i start d ≤ start+d ∧
    w.cap i (w.stamp i start d) = w.cap i start := by
  induction d with
  | zero => simp [stamp]
  | succ d ih =>
    rw [stamp]
    split
    · rename_i same
      exact ⟨by omega,by omega,same⟩
    · exact ⟨ih.1,by omega,ih.2.2⟩

theorem stamp_mono (i start : Nat) {d e : Nat} (h : d ≤ e) :
    w.stamp i start d ≤ w.stamp i start e := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step e _ ih =>
    have hi := (w.stamp_range i start e).2.1
    rw [stamp]
    split <;> omega

theorem retired_frozen (i start d : Nat) (larger : w.cap i start < w.cap i (start+d+1))
    {e : Nat} (after : d ≤ e) : w.stamp i start e = w.stamp i start d := by
  induction after with
  | refl => rfl
  | @step e le ih =>
    have h : w.cap i (start+d+1) ≤ w.cap i (start+e+1) :=
      (w.advances i (Nat.succ_le_succ (Nat.add_le_add_left le start))).larger
    rw [stamp,if_neg (by omega),ih]

theorem last_active (i start d : Nat) :
    w.stamp i start d = start+d ∨
    w.cap i start < w.cap i (w.stamp i start d + 1) := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [stamp]
    split
    · exact .inl rfl
    · rename_i different
      right
      rcases ih with eq|larger
      · have h : w.cap i start ≤ w.cap i (start+d+1) :=
          (w.advances i (by omega : start ≤ start+d+1)).larger
        rw [eq]; omega
      · exact larger

-- offsets are the numbers of intervening steps at each actual load.
-- Repeating the last offset pads an arbitrary finite observation.
def samples (i start : Nat) (offset : Nat → Nat) (j : Nat) :=
  w.tables (w.stamp i start (offset j)) i

def OrderedLoads (offset : Nat → Nat) : Prop := ∀ i j, i ≤ j → offset i ≤ offset j

theorem frames (i start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    Frames (w.samples i start offset) (w.cap i start) := by
  refine ⟨fun _ => w.sound _ _,fun j => (w.stamp_range i start (offset j)).2.2,?_⟩
  intro t u le pos bound nz
  have m := w.advances i (w.stamp_mono i start (ordered t u le))
  have left := (w.stamp_range i start (offset t)).2.2
  have right := (w.stamp_range i start (offset u)).2.2
  exact m.kept (right.trans left.symm) pos (Nat.lt_of_lt_of_eq bound left.symm) nz

def read (k old start : Nat) (offset : Nat → Nat) :=
  probe (w.samples (k%n) start offset) (w.cap (k%n) start) k old

theorem bounded_read (k old start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.read k old start offset = some (d,r) ∧ d ≤ w.cap (k%n) start := by
  obtain ⟨d,r,run,bound,_⟩ := probe_total (w.frames (k%n) start ordered) k old
  exact ⟨d,r,run,bound⟩

theorem read_point {k old start d : Nat} {r : Reply} {offset : Nat → Nat}
    (ordered : OrderedLoads offset) (run : w.read k old start offset = some (d,r)) :
    let cut := w.stamp (k%n) start (offset d)
    start ≤ cut ∧ cut ≤ start + offset d ∧ d ≤ w.cap (k%n) start ∧
    Spec (w.state cut) (.get k old) r (w.state cut) := by
  have bounds := w.stamp_range (k%n) start (offset d)
  obtain ⟨steps,answer⟩ := probe_sound (w.frames (k%n) start ordered) run
  refine ⟨bounds.1,bounds.2.1,steps,?_⟩
  generalize eq : view (w.samples (k%n) start offset d) = z at answer
  cases answer with
  | hit found => exact .hit ((congrFun eq k).trans found)
  | miss absent => exact .miss ((congrFun eq k).trans absent)

end World
end LF

namespace LF.World
open CM Project CL

-- Witnesses are auxiliary mathematical objects. An event is tagged with
-- the number of world steps consumed *after* it. A pure read costs zero
-- world steps. Writers consume one at their publication point.
abbrev Tagged := Nat × Event
def tag (id : Nat) (e : Tagged) :=
  (localEvent id e.2).map (fun ev => (e.1,ev))
def localLog (id : Nat) (es : List Tagged) := es.filterMap (tag id)
def publicLog (es : List Tagged) := (es.map Prod.snd).filterMap visible

variable {n : Nat} {w : World n} {endAt cut : Nat} {es : List Tagged}

def Effect (m : View) (event : Event) (after : View) : Prop :=
  match pointOnly event with
  | none => m = after
  | some (op,r) => Spec m op r after

inductive Play (w : World n) : Nat → List Tagged → Prop
  | start : Play w 0 []
  | snoc {t u es} (prior : Play w t es) (ev : Event)
      (adjacent : t ≤ u ∧ u ≤ t+1) (action : Effect (w.state t) ev (w.state u)) :
      Play w u (es ++ [(u,ev)])

theorem serial (played : Play w endAt es) :
    Serial ((es.map Prod.snd).filterMap pointOnly) (w.state endAt) := by
  induction played with
  | start =>
    have h : w.state 0 = fun _ => none := by
      funext k; simp [state,contents,w.init,empty_view]
    rw [h]; exact .empty
  | @snoc t u xs prev ev lim act ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil]
    unfold Effect at act
    cases eq : pointOnly ev with
    | none =>
      simp only [eq] at act
      simpa [act] using ih
    | some pair =>
      obtain ⟨op,r⟩ := pair
      simp only [eq] at act
      exact Serial.next ih act

theorem local_append (id : Nat) (x y : List Tagged) :
    localLog id (x ++ y) = localLog id x ++ localLog id y := List.filterMap_append

theorem public_append (x y : List Tagged) :
    publicLog (x ++ y) = publicLog x ++ publicLog y := by
  simp [publicLog]

theorem local_projection (id : Nat) (xs : List Tagged) :
    (xs.map Prod.snd).filterMap (localEvent id) = (localLog id xs).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons,List.filterMap_cons,localLog,tag] at ih ⊢
    cases localEvent id e.snd <;> simp [ih,localLog,tag]

-- A delayed reader may return long after its generation was replaced.
-- Insert its hidden point retrospectively at the computed cut. Preserve
-- every visible event and the entire local trace of every other call.
theorem insert_read {a k old : Nat} {r : Reply}
    (played : Play w endAt es) (within : cut ≤ endAt)
    (early : ∀ e ∈ localLog a es, e.1 ≤ cut)
    (action : Spec (w.state cut) (.get k old) r (w.state cut)) :
    ∃ ys, Play w endAt ys ∧ publicLog ys = publicLog es ∧
      ∀ j, localLog j ys = localLog j es ++
        (if j = a then [(cut,Event.point a (.get k old) r)] else []) := by
  let point := Event.point a (.get k old) r
  have place {t xs} (trace : Play w t xs) (same : cut = t) :
      ∃ ys, Play w t ys ∧ publicLog ys = publicLog xs ∧
        ∀ j, localLog j ys = localLog j xs ++
          (if j = a then [(cut,point)] else []) := by
    subst t
    refine ⟨xs ++ [(cut,point)],trace.snoc point ⟨by omega,by omega⟩ action,?_,?_⟩
    · simp [publicLog,point,visible]
    · intro j
      rw [local_append]
      by_cases eq : j = a <;> simp [point,localLog,tag,localEvent,eq]
  induction played with
  | start => exact place .start (by omega)
  | @snoc t u xs prev ev lim act ih =>
    by_cases last : cut = u
    · exact place (prev.snoc ev lim act) last
    have before : cut ≤ t := by omega
    rw [local_append] at early
    obtain ⟨ys,play,publicEq,focus⟩ :=
      ih before (fun e mem => early e (List.mem_append_left _ mem))
    refine ⟨ys ++ [(u,ev)],play.snoc ev lim act,?_,?_⟩
    · rw [public_append,public_append,publicEq]
    · intro j
      rw [local_append,local_append,focus]
      by_cases eq : j = a
      · subst j
        have absent : localLog a [(u,ev)] = [] := by
          cases hit : localEvent a ev with
          | none => simp [localLog,tag,hit]
          | some visit =>
            have h := early (u,visit) (List.mem_append_right _ (by simp [localLog,tag,hit]))
            change u ≤ cut at h
            omega
        simp [absent]
      · simp [eq]

end LF.World

namespace LF.World
open CM Project CL

inductive Stage where
  | fresh
  | pending (start : Nat) (op : Op)
  | written (start commit : Nat) (k v : Nat) (r : Bool)
  | finished

abbrev Calls := Nat → Stage

-- A history contains only public calls and replies. In particular the
-- reader constructor supplies actual observations and their times, not
-- an assumed linearization point or a sequential map postcondition.
inductive History (w : World n) : Nat → Calls → List Event → Prop
  | empty : History w 0 (fun _ => .fresh) []
  | invoke {t calls log} (prior : History w t calls log) (a : Nat) (op : Op)
      (fresh : calls a = .fresh) (valid : op.valid) :
      History w t (CM.set calls a (.pending t op)) (log ++ [.invoke a op])
  | delay {t calls log} (prior : History w t calls log) (quiet : w.op t = none) :
      History w (t+1) calls log
  | commit {t calls log a k v start r} (prior : History w t calls log)
      (active : calls a = .pending start (.put k v))
      (written : w.op t = some (.put k v,.put r)) :
      History w (t+1) (CM.set calls a (.written start (t+1) k v r)) log
  | respond {t calls log a k v start point r} (prior : History w t calls log)
      (active : calls a = .written start point k v r) :
      History w t (CM.set calls a .finished) (log ++ [.reply a (.put r)])
  | read {t calls log a k old start root offset d r} (prior : History w t calls log)
      (active : calls a = .pending start (.get k old))
      (began : start ≤ root) (ordered : OrderedLoads offset)
      (loaded : w.read k old root offset = some (d,r))
      (within : root + offset d ≤ t) :
      History w t (CM.set calls a .finished) (log ++ [.reply a r])

def Matches (a : Nat) (es : List Tagged) : Stage → Prop
  | .fresh => es = []
  | .pending t op => es = [(t,.invoke a op)]
  | .written start pt k v r => es = [(start,.invoke a (.put k v)),(pt,.point a (.put k v) (.put r))]
  | .finished => ∃ t p q op r, es = [(t,.invoke a op),(p,.point a op r),(q,.reply a r)]

theorem legal {id : Nat} {es : List Tagged} {s : Stage} (ok : Matches id (localLog id es) s) :
    Legal id ((es.map Prod.snd).filterMap (localEvent id)) := by
  rw [local_projection]
  cases s with
  | fresh => unfold Matches at ok; rw [ok]; exact .absent
  | pending _ op => unfold Matches at ok; rw [ok]; exact .pending op
  | written _ _ _ _ _ => unfold Matches at ok; rw [ok]; exact .decided _ _
  | finished =>
    obtain ⟨t,p,q,op,r,e⟩ := ok
    rw [e]; exact .finished op r

variable {n : Nat} {w : World n} {t : Nat} {calls : Calls} {log : List Event}

theorem realize (hist : History w t calls log) :
    ∃ es, Play w t es ∧ publicLog es = log ∧
    ∀ id, Matches id (localLog id es) (calls id) := by
  induction hist with
  | empty => exact ⟨[],.start,rfl,fun _ => rfl⟩
  | @invoke t c l prior a op fresh valid ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.invoke a op)],play.snoc (.invoke a op) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [fresh] at base
        change localLog a es = [] at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @delay t c l prior quiet ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [quiet] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.silent)],play.snoc (.silent) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j; rw [local_append]; simpa [localLog,tag,localEvent] using f j
  | @commit t c l a k v start r prior active written ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [written] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.point a (.put k v) (.put r))],play.snoc (.point a (.put k v) (.put r)) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @respond t c l a k v start pt r prior active ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.reply a (.put r))],play.snoc (.reply a (.put r)) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,pt,t,.put k v,.put r,by simp [localLog,tag,localEvent]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @read t c l a k old start root offset d r prior active began order loaded within ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    obtain ⟨lo,hi,_,spec⟩ := w.read_point order loaded
    let cut := w.stamp (k%n) root (offset d)
    have base := f a
    rw [active] at base
    unfold Matches at base
    have early : ∀ e ∈ localLog a es, e.1 ≤ cut := by
      rw [base]
      simp only [List.mem_singleton]
      rintro e rfl
      exact Nat.le_trans began lo
    obtain ⟨ys,playing,visibleEq,focus⟩ := insert_read play (Nat.le_trans hi within) early spec
    refine ⟨ys ++ [(t,.reply a r)],playing.snoc (.reply a r) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,visibleEq,shown]; rfl
    · intro j
      rw [local_append,focus]
      by_cases eq : j = a
      · subst j
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,cut,t,.get k old,r,by simp [localLog,tag,localEvent,cut]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using f j

theorem linearizable (hist : History w t calls log) : Linearizable log (w.state t) := by
  obtain ⟨es,play,shown,f⟩ := realize hist
  exact ⟨es.map Prod.snd,shown,fun id => legal (f id),serial play⟩

end LF.World

namespace LF
open CM Project CL

-- Relate every abstract commit to the physical shape transition. A store
-- leaves the chain alone, a growth adds exactly one fresh generation.
theorem chain_step {n : Nat} {b c : Tables} {action : Option (Op × Reply)}
    {s : Life.State} (open_ : s.closed = false) (step : Tick n b action c)
    (i : Nat) (size : Life.current s.live = (b i).f_cap) :
    ∃ t, Life.Step s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = (c i).f_cap := by
  cases step with
  | idle => exact ⟨s,.unchanged open_,open_,rfl,size⟩
  | @write k v ok grant obj valid pub =>
    by_cases same : i = k % n
    · subst i
      rw [show CM.set b (k%n) obj (k%n) = obj by simp [CM.set]]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact ⟨s,.unchanged open_,open_,rfl,size⟩
      | grow nz need limit allowed run new =>
        have guard : Life.current s.live ≤ Life.guardCap := by rw [size]; exact limit
        refine ⟨Life.publish s,.grow open_ guard,open_,rfl,?_⟩
        change nextSize (Life.current s.live) = obj.f_cap
        rw [size,new]
    · exact ⟨s,.unchanged open_,open_,rfl,by simpa [CM.set,same] using size⟩

namespace World
variable {n : Nat} {w : World n} {i root last : Nat}

-- Follow the selected shard through every intervening commit. The physical
-- chain remains reachable and the captured block (if any) is still live.
theorem during {s : Life.State} (h : Life.Reached s) (open_ : s.closed = false)
    (active : 0 < s.active) (size : Life.current s.live = w.cap i root) (le : root ≤ last) :
    ∃ t, Life.Reached t ∧ Life.Busy s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = w.cap i last ∧ (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed := by
  induction le with
  | refl => exact ⟨s,h,.refl _,open_,rfl,size,fun _ mem => mem,rfl⟩
  | @step u _ ih =>
    obtain ⟨v,hv,busy,op,count,cap,_,_⟩ := ih
    obtain ⟨t,st,good,nochange,linked⟩ := chain_step op (w.step u) i cap
    have span := Life.Busy.next busy (show 0 < v.active by omega) st
    have keep := Life.retained span
    exact ⟨t,.step hv st,span,good,nochange.trans count,linked,keep.2,keep.1⟩

theorem live_root (w : World n) (i root : Nat) :
    ∃ s, Life.Reached s ∧ s.closed = false ∧ 0 < s.active ∧
      Life.current s.live = w.cap i root := by
  let s : Life.State := {Life.start with active := 1}
  have init : Life.Reached s := .step .initial (.enter rfl)
  have zero : Life.current s.live = w.cap i 0 := by rw [cap,w.init]; rfl
  obtain ⟨t,h,_,op,c,z,_⟩ := during init rfl (Nat.zero_lt_succ 0) zero (Nat.zero_le root)
  exact ⟨t,h,op,by rw [c]; exact Nat.zero_lt_succ 0,z⟩

def cRead (w : World n) (k old root : Nat) (offset : Nat → Nat) :=
  let i := extractedRoute n k
  extracted (w.samples i root offset) (w.cap i root) k old

theorem read_refinement (width : WidthOK n) (w : World n) (k old root : Nat)
    (offset : Nat → Nat) : w.cRead k old root offset = w.read k old root offset := by
  simp only [cRead,extracted_route n k width,extracted_eq,read]

theorem progress (width : WidthOK n) (w : World n) (k old root : Nat)
    {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.cRead k old root offset = some (d,r) ∧ d ≤ w.cap (k%n) root := by
  rw [read_refinement width]
  exact w.bounded_read k old root ordered

-- A completed read can always be added to this public prefix. The cut is
-- synthesized, including when later writes have already responded.
theorem verified {log : List Event} {calls : Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last) :
    d ≤ w.cap (k%n) root ∧
    Linearizable (log ++ [.reply a r]) (w.state last) ∧
    (∀ s, Life.Reached s → s.closed = false → 0 < s.active →
      Life.current s.live = w.cap (k%n) root →
      ∃ t, Life.Reached t ∧ Life.Busy s t ∧ Life.current t.live = w.cap (k%n) last ∧
        (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed ∧
        (t.live = [] ∨ Life.bytes t.live < 2 * (16 + 16 * w.cap (k%n) last))) := by
  rw [read_refinement width] at actual
  have point := w.read_point ordered actual
  refine ⟨point.2.2.1,linearizable (History.read hist pending began ordered actual finish),?_⟩
  intro s h op busy size
  obtain ⟨t,g,span,_,_,linked,kept,freed⟩ := during h op busy size (show root ≤ last by omega)
  refine ⟨t,g,span,linked,kept,freed,?_⟩
  rw [← linked]
  exact (Life.geometric (Life.chain g)).imp_right (fun a => a.2.2.2)

end World
end LF

#print axioms LF.carry
#print axioms LF.probe_room
#print axioms LF.probe_bounds
#print axioms LF.probe_loop
#print axioms LF.probe_observed
#print axioms LF.observed_spec
#print axioms LF.probe_total
#print axioms LF.probe_sound
#print axioms LF.extracted_route
#print axioms LF.extracted_eq
#print axioms LF.extracted_total
#print axioms LF.extracted_reply
#print axioms LF.Life.growth_safe
#print axioms LF.Life.guard_exact
#print axioms LF.Life.geometric
#print axioms LF.Life.safe_blocks
#print axioms LF.Life.attempt_step
#print axioms LF.Life.denied
#print axioms LF.Life.accounted
#print axioms LF.Life.chain
#print axioms LF.Life.exact_id
#print axioms LF.Life.balance
#print axioms LF.Life.protected_step
#print axioms LF.Life.retained
#print axioms LF.Life.collect_exact
#print axioms LF.Life.retired
#print axioms LF.Life.close_exact
#print axioms LF.stationary
#print axioms LF.advance_trans
#print axioms LF.alloc_limit
#print axioms LF.publish_possible
#print axioms LF.publish_sound
#print axioms LF.tick_sound
#print axioms LF.World.sound
#print axioms LF.World.advances
#print axioms LF.World.stamp_range
#print axioms LF.World.stamp_mono
#print axioms LF.World.retired_frozen
#print axioms LF.World.last_active
#print axioms LF.World.frames
#print axioms LF.World.bounded_read
#print axioms LF.World.read_point
#print axioms LF.World.serial
#print axioms LF.World.local_append
#print axioms LF.World.public_append
#print axioms LF.World.local_projection
#print axioms LF.World.insert_read
#print axioms LF.World.legal
#print axioms LF.World.realize
#print axioms LF.World.linearizable
#print axioms LF.chain_step
#print axioms LF.World.during
#print axioms LF.World.live_root
#print axioms LF.World.read_refinement
#print axioms LF.World.progress
#print axioms LF.World.verified

namespace Epoch

-- Extracted from the individual SC samples in scan and the branch that
-- unlinks and frees a retired generation in cm_collect. The C loop has
-- exactly 256 iterations. These definitions also describe list prefixes.
def step (low stamp : Nat) : Nat :=
  if stamp ≠ 0 ∧ stamp < low then stamp else low

def floorStamp (samples : List Nat) : Nat :=
  samples.foldl step 18446744073709551615

def eligible (retired : Nat) (samples : List Nat) : Prop :=
  retired < floorStamp samples

end Epoch

namespace Epoch
open CM Project CL LF

-- Layout of this provider. The old 16-byte header leaves the same maximum
-- whole cell count as the 24-byte header on this particular 64-bit ABI.
theorem layout {n : Nat} (width : WidthOK n) :
    0 < 16512 + 128*n ∧ 16512 + 128*n ≤ maxWord ∧ (16512 + 128*n) % 64 = 0 ∧
    (∀ j < 256, 128 + j*64 + 64 ≤ 16512) ∧
    (∀ i < n, 16512 + i*128 + 128 ≤ 16512 + 128*n) := by
  have hi := width.2.1
  unfold maxWord
  refine ⟨by omega,by omega,?_,fun j hj => by omega,fun i hi => by omega⟩
  rw [Nat.add_mod,Nat.mul_mod]; simp

def limit := (maxWord - 24) / 16
theorem allocation (cap : Nat) :
    ((limit - 1) / 2 = maxOld) ∧ (cap ≤ maxOld ↔ 24 + 16 * nextSize cap ≤ maxWord) := by
  refine ⟨by decide,?_⟩
  unfold maxOld maxWord nextSize
  split <;> omega

variable {n : Nat} (w : World n)

-- Logical publication events and later clock bumps need not coincide.
-- The first publication from a null root does not retire anything.
def publications (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if w.cap i t = w.cap i (t+1) then publications i t else publications i t + 1

theorem size_step (i t : Nat) :
    w.cap i (t+1) = w.cap i t ∨
    (w.cap i (t+1) = nextSize (w.cap i t) ∧ w.cap i t ≤ maxOld) := by
  unfold World.cap
  generalize h : w.tables t = b
  generalize g : w.tables (t+1) = c
  have tick := w.step t
  rw [h,g] at tick
  generalize w.op t = action at tick
  cases tick with
  | idle => exact .inl rfl
  | @write k v ok grant obj valid pub =>
    by_cases eq : i = k%n
    · subst i
      simp only [CM.set,if_true]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact .inl rfl
      | grow _ _ small _ _ size => exact .inr ⟨size,small⟩
    · simp [CM.set,eq]

theorem capacity (i t : Nat) :
    (publications w i t = 0 ∧ w.cap i t = 0 ∨
     0 < publications w i t ∧ w.cap i t + 1 = 8 * 2 ^ publications w i t) ∧
    w.cap i t ≤ limit := by
  induction t with
  | zero =>
    have z : w.cap i 0 = 0 := by rw [World.cap,w.init]; rfl
    exact ⟨.inl ⟨rfl,z⟩,by omega⟩
  | succ t ih =>
    rw [publications]
    rcases size_step w i t with same|⟨size,small⟩
    · rw [same,if_pos rfl]; exact ih
    have bound := (allocation _).2.mp small
    have ne : w.cap i t ≠ w.cap i (t+1) := by unfold nextSize at size; split at size <;> omega
    rw [if_neg ne,size]
    refine ⟨.inr ⟨by omega,?_⟩,by unfold limit; omega⟩
    rcases ih.1 with ⟨z,empty⟩|⟨nz,val⟩
    · rw [z,empty]; decide
    · have pos : 0 < w.cap i t := by
        have h := Nat.two_pow_pos (publications w i t)
        omega
      rw [nextSize, if_neg (Nat.ne_of_gt pos),Nat.pow_succ]; omega

theorem bounded (i t : Nat) : publications w i t ≤ 56 := by
  obtain ⟨cases_,hi⟩ := capacity w i t
  rcases cases_ with z|⟨_,eq⟩
  · omega
  apply Nat.le_of_not_gt
  intro big
  have h : 2^57 ≤ 2^(publications w i t) :=
    Nat.pow_le_pow_right (by decide) big
  unfold limit maxWord at hi
  omega

-- Count each shard's fetch_add events in the SC prefix. A completed
-- increment consumes a distinct noninitial publication on that shard.
structure Meter (w : World n) where
  count : Nat → Nat → Nat
  ordered : ∀ i a b, a ≤ b → count i a ≤ count i b
  charged : ∀ i t, count i t ≤ publications w i t - 1

variable {w} (m : Meter w)

def ticks (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => ticks t j + m.count j t

def clock (t : Nat) := 1 + ticks m t n

theorem tick_bounds (t u j : Nat) (le : t ≤ u) :
    ticks m t j ≤ ticks m u j ∧ ticks m u j ≤ 55*j := by
  induction j with
  | zero => simp [ticks]
  | succ j ih =>
    rw [ticks,ticks]
    have h := m.ordered j t u le
    have g := m.charged j u
    have b := bounded w j u
    omega

theorem no_wrap (width : WidthOK n) {t u : Nat} (le : t ≤ u) :
    0 < clock m t ∧ clock m t ≤ clock m u ∧ clock m u ≤ 14081 ∧ clock m u < maxWord := by
  have hi := width.2.1
  have b := tick_bounds m t u n le
  unfold clock maxWord
  omega

end Epoch

namespace Epoch
open CM CL LF

-- These equivalences use the guard scan extracted from the C loop.
theorem fold_iff (r a : Nat) (xs : List Nat) :
    r < xs.foldl step a ↔ r < a ∧ ∀ x ∈ xs, x = 0 ∨ r < x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.forall_mem_cons]
    unfold step
    split <;> constructor
    all_goals
      intro h
      first
      | exact ⟨by omega, by omega,h.2⟩
      | exact ⟨by omega,h.2.2⟩

theorem eligible_iff (r : Nat) (xs : List Nat) :
    eligible r xs ↔ r < maxWord ∧ ∀ x ∈ xs, x = 0 ∨ r < x := fold_iff _ _ _

theorem blocks_equal (r : Nat) (pos : 0 < r) {xs : List Nat} (mem : r ∈ xs) :
    ¬ eligible r xs := by
  intro e
  have h := ((eligible_iff _ _).mp e).2 _ mem
  omega

-- A successful zero-to-stamp CAS and a release to zero are the only
-- possible changes of a slot. A failed CAS leaves the state unchanged.
abbrev Slot := Fin 256
structure Bus where
  atCut : Slot → Nat → Nat
  change : ∀ j t, atCut j t = 0 ∨ atCut j (t+1) = 0 ∨ atCut j (t+1) = atCut j t

variable {n : Nat} {w : World n} {m : Meter w} {bus : Bus}

-- Read the clock, possibly wait, then install the value. The protected
-- interval starts with the successful CAS. There is no token before it.
structure Ticket (m : Meter w) (bus : Bus) where
  slot : Slot
  load : Nat
  pin : Nat
  sampled : load ≤ pin
  empty : bus.atCut slot pin = 0
  claimed : bus.atCut slot (pin+1) = clock m load

def Ticket.held (p : Ticket m bus) (root last : Nat) : Prop :=
  p.pin < root ∧ root ≤ last ∧ ∀ t, p.pin < t → t ≤ last → bus.atCut p.slot t ≠ 0

theorem Ticket.stable {p : Ticket m bus} {root last t : Nat} (h : p.held root last)
    (left : p.pin < t) (right : t ≤ last) :
    bus.atCut p.slot t = clock m p.load := by
  change p.pin + 1 ≤ t at left
  induction left with
  | refl => exact p.claimed
  | @step s le ih =>
    have a := h.2.2 s le (by omega)
    have b := h.2.2 (s+1) (Nat.le.step le) right
    exact (((bus.change p.slot s).resolve_left a).resolve_left b).trans (ih (by omega))

-- A sweep has a separate cut for each sample. We do not assume that
-- all the returned stamps coexisted. Even the order of slots is immaterial.
structure Scan (bus : Bus) (before : Nat) where
  time : Slot → Nat
  done : ∀ j, time j ≤ before

def Scan.values {t : Nat} (s : Scan bus t) : List Nat :=
  List.ofFn (fun j => bus.atCut j (s.time j))

theorem Scan.contains {t : Nat} (s : Scan bus t) (j : Slot) :
    bus.atCut j (s.time j) ∈ s.values := List.mem_ofFn.mpr ⟨j,rfl⟩

theorem Scan.exact {t r : Nat} (s : Scan bus t) (small : r < maxWord) :
    eligible r s.values ↔ ∀ j, bus.atCut j (s.time j) = 0 ∨ r < bus.atCut j (s.time j) := by
  rw [eligible_iff]
  refine ⟨fun h j => h.2 _ (s.contains j),fun h => ⟨small,?_⟩⟩
  intro x mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact h j

-- Shard-local allocation identity is capacity, strictly increasing on
-- replacement. The replacement occurs at swap -> swap+1. The later
-- fetch_add may be delayed and other shards can advance the clock first.
structure Old where
  cap : Nat
  swap : Nat
  bump : Nat
  deriving DecidableEq

def Old.valid (g : Old) (w : World n) (i : Nat) :=
  0 < g.cap ∧ w.cap i g.swap = g.cap ∧ g.cap < w.cap i (g.swap+1) ∧ g.swap < g.bump

def Old.tag (g : Old) (m : Meter w) := clock m g.bump

theorem Old.captured {g : Old} {i root : Nat} (ok : g.valid w i) (eq : w.cap i root = g.cap) :
    root ≤ g.swap := by
  apply Nat.le_of_not_gt
  intro big
  have later : w.cap i (g.swap+1) ≤ w.cap i root := (w.advances i big).larger
  have := ok.2.2.1
  omega

-- If the reader can still dereference this generation, the sample for
-- its slot must observe its own stamp, at most the retirement stamp.
theorem protect {i root last t : Nat} {g : Old} {p : Ticket m bus}
    (ok : g.valid w i) (eq : w.cap i root = g.cap) (held : p.held root last)
    (s : Scan bus t) (after : ∀ j, g.bump < s.time j) (now : t ≤ last) :
    ¬ eligible (g.tag m) s.values := by
  have captured := Old.captured ok eq
  have earlier : p.load ≤ g.bump :=
    Nat.le_trans p.sampled (by have := held.1; have := ok.2.2.2; omega)
  have stable := Ticket.stable held
    (show p.pin < s.time p.slot by
      have := held.1; have := ok.2.2.2; have := after p.slot; omega)
    (Nat.le_trans (s.done _) now)
  have seen := s.contains p.slot
  rw [stable] at seen
  intro e
  have bad := ((eligible_iff _ _).mp e).2 _ seen
  have le := (tick_bounds m _ _ n earlier).1
  unfold Old.tag clock at bad
  omega

-- A late announcement that a particular sample misses cannot subsequently
-- capture the old root, irrespective of the sampled clock's age.
theorem late {g : Old} {i root t : Nat} (ok : g.valid w i) {p : Ticket m bus}
    (s : Scan bus t) (after : g.bump < s.time p.slot) (miss : s.time p.slot ≤ p.pin)
    (began : p.pin < root) : g.cap < w.cap i root := by
  have later : g.swap + 1 ≤ root := by have := ok.2.2.2; omega
  exact Nat.lt_of_lt_of_le ok.2.2.1 (w.advances i later).larger

theorem newer {g : Old} {i root : Nat} (ok : g.valid w i) {p : Ticket m bus}
    (high : g.tag m < clock m p.load) (began : p.pin < root) : g.cap < w.cap i root := by
  have later : g.bump < p.load := by
    apply Nat.lt_of_not_ge
    intro le
    have := (tick_bounds m _ _ n le).1
    unfold Old.tag clock at high
    omega
  have order : g.swap+1 ≤ root := by have := ok.2.2.2; have := p.sampled; omega
  exact Nat.lt_of_lt_of_le ok.2.2.1 (w.advances i order).larger

end Epoch

namespace Epoch
open LF CM CL Project

variable {n : Nat} (w : World n)

-- Permanent ghost log of successful allocations. Each capacity belongs
-- to exactly one generation of a particular shard, even with address reuse.
def issued (i : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => if w.cap i t = w.cap i (t+1) then issued i t else w.cap i (t+1) :: issued i t

theorem identities (i t : Nat) :
    (issued w i t).Nodup ∧ (issued w i t).length = publications w i t ∧
    (∀ a ∈ issued w i t, 0 < a ∧ a ≤ w.cap i t) ∧
    (0 < w.cap i t → w.cap i t ∈ issued w i t) := by
  induction t with
  | zero => simp [issued,publications,World.cap,w.init,Obj.empty]
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have larger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, ih.1⟩, by simp [ih.2.1],?_,by simp⟩
    · have := ih.2.2.1 _ h
      omega
    intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · omega
    · have := ih.2.2.1 a old
      omega

theorem was_issued (i : Nat) {a b : Nat} (le : a ≤ b) (pos : 0 < w.cap i a) :
    w.cap i a ∈ issued w i b := by
  induction le with
  | refl => exact (identities w i a).2.2.2 pos
  | step _ ih =>
    rw [issued]
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

def cost (cap : Nat) := 24 + 16*cap
def bytes (xs : List Nat) := (xs.map cost).sum

theorem sum_bytes (i t : Nat) :
    (w.cap i t = 0 ∧ bytes (issued w i t) = 0 ∧ publications w i t = 0) ∨
    (0 < w.cap i t ∧ bytes (issued w i t) + 272 = 2 * cost (w.cap i t) + 8*publications w i t) := by
  induction t with
  | zero => rw [World.cap,w.init]; exact .inl ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have size := ((size_step w i t).resolve_left (Ne.symm eq)).1
    have add : ∀ x xs, bytes (x :: xs) = cost x + bytes xs := by simp [bytes]
    rw [add]
    right
    unfold cost at *
    unfold nextSize at size
    split at size <;> omega

theorem bytes_perm {a b : List Nat} (p : a.Perm b) : bytes a = bytes b := by

  unfold bytes
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

-- The locked list walk keeps exactly the nodes for which the extracted
-- predicate is false. Release order among different sweeps is irrelevant.
structure Book where
  waiting : List Old
  paid : List Old

variable {w} (m : Meter w) (bus : Bus) (i : Nat)

def keep (xs : List Nat) (g : Old) := decide (floorStamp xs ≤ g.tag m)
def sweep (b : Book) (xs : List Nat) : Book :=
  ⟨b.waiting.filter (keep m xs), b.waiting.filter (fun g => !keep m xs g) ++ b.paid⟩
def active (cap : Nat) := if cap = 0 then [] else [cap]
def live (cap : Nat) (b : Book) := active cap ++ b.waiting.map Old.cap
def allCaps (cap : Nat) (b : Book) := live cap b ++ b.paid.map Old.cap

theorem sweep_kept (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).waiting ↔ g ∈ b.waiting ∧ ¬ eligible (g.tag m) xs := by
  simp [sweep,keep,eligible]

theorem sweep_paid (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).paid ↔ (g ∈ b.waiting ∧ eligible (g.tag m) xs) ∨ g ∈ b.paid := by
  simp [sweep,keep,eligible]

theorem sweep_perm (b : Book) (xs : List Nat) (cap : Nat) :
    (allCaps cap (sweep m b xs)).Perm (allCaps cap b) := by
  have both := (List.filter_append_perm (keep m xs) b.waiting).map Old.cap
  rw [List.map_append] at both
  simpa only [allCaps,live,sweep,List.map_append,List.append_assoc] using
    (both.append_right (b.paid.map Old.cap)).append_left (active cap)

-- Even if every sampled slot is busy, one pass removes the entire backlog
-- when all observed tickets postdate each retirement. No progress claim
-- is made if an old ticket lingers or no more passes run.
theorem drained {t : Nat} (width : WidthOK n) (b : Book) (s : Scan bus t)
    (fresh : ∀ g ∈ b.waiting, ∀ j, bus.atCut j (s.time j) = 0 ∨
        g.tag m < bus.atCut j (s.time j)) :
    (sweep m b s.values).waiting = [] ∧ (sweep m b s.values).paid = b.waiting ++ b.paid := by
  have ready : ∀ g ∈ b.waiting, g.tag m < floorStamp s.values := by
    intro g mem
    exact (s.exact (no_wrap m width (Nat.le_refl g.bump)).2.2.2).mpr (fresh g mem)
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro g mem
    simp [keep,Nat.not_le.mpr (ready g mem)]
  · have eq : b.waiting.filter (fun g => !keep m s.values g) = b.waiting := by
      apply List.filter_eq_self.mpr
      intro g mem
      simp [keep,Nat.not_le.mpr (ready g mem)]
    simp [sweep,eq]

-- At replacement, record the future bump cut as a ghost field. No sample
-- for a candidate can precede that bump. A stalled writer may hold the
-- lock indefinitely, in which case this shard simply takes no sweep step.
inductive Ledger : Nat → Book → Prop
  | start : Ledger 0 ⟨[],[]⟩
  | same {t b} (before : Ledger t b) (eq : w.cap i t = w.cap i (t+1)) :
      Ledger (t+1) b
  | first {t b} (before : Ledger t b) (zero : w.cap i t = 0) (pos : 0 < w.cap i (t+1)) :
      Ledger (t+1) b
  | retire {t b bump} (before : Ledger t b) (pos : 0 < w.cap i t)
      (larger : w.cap i t < w.cap i (t+1)) (later : t < bump) :
      Ledger (t+1) ⟨⟨w.cap i t,t,bump⟩ :: b.waiting, b.paid⟩
  | collect {t b} (before : Ledger t b) (s : Scan bus t)
      (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j) :
      Ledger t (sweep m b s.values)

variable {m bus i} {t : Nat} {b : Book}

theorem accounted (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Perm (issued w i t) := by
  induction h with
  | start => rw [World.cap,w.init]; exact List.Perm.refl []
  | same _ eq ih => rw [issued,if_pos eq,← eq]; exact ih
  | @first z b _ zero pos ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,zero,Nat.ne_of_gt pos] using ih.cons (w.cap i (z+1))
  | @retire z b _ _ pos larger _ ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,Nat.ne_of_gt pos,Nat.ne_of_gt (Nat.lt_trans pos larger)]
      using ih.cons (w.cap i (z+1))
  | collect _ s _ ih => exact (sweep_perm m _ _ _).trans ih

theorem retired_valid (h : Ledger m bus i t b) : ∀ g ∈ b.waiting, g.valid w i := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih => exact ih
  | retire _ pos larger later ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨pos,rfl,larger,later⟩
    · exact ih g old
  | collect _ _ _ ih =>
    intro g mem
    exact ih g ((sweep_kept _ _ _ _).mp mem).1

end Epoch

namespace Epoch
open LF CM CL Project

variable {n : Nat} {w : World n} {m : Meter w} {bus : Bus}
variable {i t root last : Nat} {b : Book} {p : Ticket m bus}

-- No admitted map execution is excluded just because it has growth.
-- Deferred collection is always a valid lifetime execution.
theorem realizable (m : Meter w) (bus : Bus) (i t : Nat) :
    ∃ b, Ledger m bus i t b := by
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨b,h⟩ := ih
    by_cases eq : w.cap i t = w.cap i (t+1)
    · exact ⟨_,.same h eq⟩
    have bigger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    by_cases zero : w.cap i t = 0
    · exact ⟨_,.first h zero (by omega)⟩
    exact ⟨_,.retire h (by omega) bigger (Nat.lt_succ_self t)⟩

-- An induction over every sweep in any prefix, including those before
-- the root was observed. Authorized frees always miss the captured block.
theorem never_paid (h : Ledger m bus i t b) (guard : p.held root last) (le : t ≤ last) :
    w.cap i root ∉ b.paid.map Old.cap := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih | retire _ _ _ _ ih => exact ih (by omega)
  | collect before s locked ih =>
    intro mem
    obtain ⟨g,paid,eq⟩ := List.mem_map.mp mem
    rcases (sweep_paid _ _ _ _).mp paid with ⟨wait,free⟩|prev
    · exact protect (retired_valid before g wait) eq.symm guard s (locked g wait) le free
    · exact ih le (List.mem_map.mpr ⟨g,prev,eq⟩)

theorem retained (h : Ledger m bus i t b) (guard : p.held root last)
    (begin_ : root ≤ t) (le : t ≤ last) (nz : 0 < w.cap i root) :
    w.cap i root ∈ live (w.cap i t) b ∧ w.cap i root ∉ b.paid.map Old.cap := by
  have mem := (accounted h).mem_iff.mpr (was_issued w i begin_ nz)
  have safe := never_paid h guard le
  exact ⟨(List.mem_append.mp mem).resolve_right safe,safe⟩

theorem exact_id (h : Ledger m bus i t b) (a : Nat) :
    (live (w.cap i t) b).count a + (b.paid.map Old.cap).count a =
    if a ∈ issued w i t then 1 else 0 := by
  rw [← List.count_append]
  have rec_ := (accounted h).count_eq a
  unfold allCaps at rec_
  rw [rec_]
  by_cases mem : a ∈ issued w i t
  · rw [if_pos mem]
    have low := List.count_pos_iff.mpr mem
    have high := List.nodup_iff_count.mp (identities w i t).1 a
    omega
  · rw [if_neg mem]
    exact List.count_eq_zero_of_not_mem mem

-- Under the owner's final exclusive barrier the destroy loop frees the
-- remaining live list. Its releases together with all prior sweeps are
-- precisely the successful publications, with no duplicate identity.
theorem destroy_exact (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Nodup ∧
    (allCaps (w.cap i t) b).length = publications w i t ∧
    ∀ a ∈ issued w i t, (allCaps (w.cap i t) b).count a = 1 := by
  have ids := identities w i t
  have perm := accounted h
  refine ⟨perm.nodup_iff.mpr ids.1,perm.length_eq.trans ids.2.1,?_⟩
  intro a mem
  simpa [allCaps,mem] using exact_id h a

theorem storage (h : Ledger m bus i t b) :
    bytes (live (w.cap i t) b) ≤ 2 * cost (w.cap i t) + 176 ∧
    (live (w.cap i t) b).length ≤ 56 ∧ b.paid.length ≤ 56 := by
  have total := bytes_perm (accounted h)
  have len := (destroy_exact h).2.1
  have count := bounded w i t
  have sum_ := sum_bytes w i t
  have e : bytes (allCaps (w.cap i t) b) =
      bytes (live (w.cap i t) b) + bytes (b.paid.map Old.cap) := by
    simp [allCaps,bytes]
  simp only [allCaps,List.length_append,List.length_map] at len
  omega

-- If all active samples come from clock loads following each retirement
-- increment, collection finishes in this pass, even with all slots in use.
theorem online (h : Ledger m bus i t b) (width : WidthOK n) (s : Scan bus t)
    (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j)
    (bumped : ∀ g ∈ b.waiting, g.tag m < clock m (g.bump + 1))
    (fresh : ∀ j, bus.atCut j (s.time j) = 0 ∨
      ∃ u, bus.atCut j (s.time j) = clock m u ∧ ∀ g ∈ b.waiting, g.bump < u) :
    Ledger m bus i t ⟨[],b.waiting ++ b.paid⟩ := by
  have done := drained m bus width b s (by
    intro g mem j
    rcases fresh j with zero|⟨u,eq,late⟩
    · exact .inl zero
    · rw [eq]
      exact .inr (Nat.lt_of_lt_of_le (bumped g mem) (no_wrap m width (late g mem)).2.1))
  have result := Ledger.collect h s locked
  have e : sweep m b s.values = ⟨[],b.waiting ++ b.paid⟩ := by
    generalize sweep m b s.values = z at *
    cases z
    simp_all
  rw [e] at result
  exact result

-- Compose the M14 typed probe and public history with the M15 online
-- lifetime at every cut through the final observation, including while
-- stalled between loads. The reply can become visible after unpin.
theorem verified {log : List Event} {calls : World.Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : World.History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : World.OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last)
    (guard : p.held root (root + offset d)) :
    d ≤ w.cap (k%n) root ∧ Linearizable (log ++ [.reply a r]) (w.state last) ∧
    ∀ u book, root ≤ u → u ≤ root + offset d → Ledger m bus (k%n) u book →
      0 < w.cap (k%n) root →
      (live (w.cap (k%n) u) book).count (w.cap (k%n) root) = 1 ∧
      (book.paid.map Old.cap).count (w.cap (k%n) root) = 0 ∧
      bytes (live (w.cap (k%n) u) book) ≤ 2 * cost (w.cap (k%n) u) + 176 := by
  rw [World.read_refinement width] at actual
  have bound := (w.read_point ordered actual).2.2.1
  refine ⟨bound, World.linearizable (World.History.read hist pending began ordered actual finish),?_⟩
  intro u book begin_ le ledger nz
  have safe := (retained ledger guard begin_ le nz).2
  have sum_ := exact_id ledger (w.cap (k%n) root)
  rw [if_pos (was_issued w _ begin_ nz),List.count_eq_zero_of_not_mem safe,Nat.add_zero] at sum_
  exact ⟨sum_,List.count_eq_zero_of_not_mem safe,(storage ledger).1⟩

end Epoch

#print axioms Epoch.layout
#print axioms Epoch.allocation
#print axioms Epoch.size_step
#print axioms Epoch.capacity
#print axioms Epoch.bounded
#print axioms Epoch.tick_bounds
#print axioms Epoch.no_wrap
#print axioms Epoch.fold_iff
#print axioms Epoch.eligible_iff
#print axioms Epoch.blocks_equal
#print axioms Epoch.Ticket.stable
#print axioms Epoch.Scan.contains
#print axioms Epoch.Scan.exact
#print axioms Epoch.Old.captured
#print axioms Epoch.protect
#print axioms Epoch.late
#print axioms Epoch.newer
#print axioms Epoch.identities
#print axioms Epoch.was_issued
#print axioms Epoch.sum_bytes
#print axioms Epoch.bytes_perm
#print axioms Epoch.sweep_kept
#print axioms Epoch.sweep_paid
#print axioms Epoch.sweep_perm
#print axioms Epoch.drained
#print axioms Epoch.accounted
#print axioms Epoch.retired_valid
#print axioms Epoch.realizable
#print axioms Epoch.never_paid
#print axioms Epoch.retained
#print axioms Epoch.exact_id
#print axioms Epoch.destroy_exact
#print axioms Epoch.storage
#print axioms Epoch.online
#print axioms Epoch.verified


namespace Inc

-- Extracted from the typed writer, slice loops and segment address calculations.
-- Bounds are exclusive. 'used' counts committed keys before this put.
def unitSize (cap : Nat) := (cap+1)/8
def span (q : Nat) := (q+3)/4
def beginInit (q : Nat) := 4*q - 2*span q
def beginCopy (q : Nat) := 4*q - span q
def initStart (q used : Nat) := (used - beginInit q)*64
def copyStart (q used : Nat) := (used - beginCopy q)*32
def initEnd (q used cap : Nat) := min (initStart q used + 64) cap
def copyEnd (q used cap : Nat) := min (copyStart q used + 32) cap
def mirror (index q used : Nat) : Prop := beginCopy q ≤ used ∧ index < copyStart q used
def block (i : Nat) := i / 1024
def offset (i : Nat) := i % 1024
def blocks (cap : Nat) := (cap + 1023) / 1024
def cells (cap start : Nat) := min 1024 (cap - start)

end Inc

-- Reuse the original M9 one-cell proofs in the assembled certificate.
-- A shadow is an ordered hash map of exactly the first j source slots.
namespace Inc
open Project F_table_put CL
abbrev Image (o : Obj) (n j : Nat) (x y : Buf) := Moved o n j x y

theorem skip {o : Obj} {n j : Nat} {x y : Buf} (h : Image o n j x y)
    (zero : o.f_keys.buf.data j = 0) : Image o n (j+1) x y := moved_skip h zero

theorem missing {o : Obj} {n j : Nat} {x y : Buf} (h : Image o n j x y)
    (ord : Ordered o.f_keys.buf) (hj : j < o.f_keys.buf.size) (nz : o.f_keys.buf.data j ≠ 0)
    (v : Nat) : ¬ Entry x y n (o.f_keys.buf.data j) v := next_absent h ord hj nz v

theorem copy_one {o : Obj} {n j z : Nat} {x y : Buf} (h : Image o n j x y)
    (kw : o.f_keys.buf.data j ≤ maxWord) (vw : o.f_values.buf.data j ≤ maxWord)
    (nz : o.f_keys.buf.data j ≠ 0) (s : Stop x (o.f_keys.buf.data j) z)
    (zero : x.data z = 0) (absent : ∀ v, ¬ Entry x y n (o.f_keys.buf.data j) v) :
    Image o n (j+1) (x.put z (o.f_keys.buf.data j)) (y.put z (o.f_values.buf.data j)) :=
  moved_add h kw vw nz s zero absent
end Inc

namespace Inc
open Project CL LF

-- q is the only scale in the schedule. C stores neither a second cursor
-- nor an independently updated phase flag. A failed reserve or overwrite
-- cannot change the cursor.
def Form (c q : Nat) : Prop := c + 1 = 8*q ∧ 2 ≤ q ∧ c ≤ Epoch.limit

theorem unit_exact {c q : Nat} (h : Form c q) :
    unitSize c = q ∧ c/2 = 4*q-1 ∧ 0 < c ∧ nextSize c + 1 = 16*q := by
  unfold Form at h
  unfold unitSize nextSize
  split <;> omega

theorem double {c q : Nat} (h : Form c q) (fits : c ≤ maxOld) :
    Form (nextSize c) (2*q) ∧ nextSize c ≤ maxWord/8 := by
  have big := (unit_exact h).2.2.2
  have size := (Epoch.allocation c).2.mp fits
  unfold Form Epoch.limit at *
  omega

theorem windows (q : Nat) (h : 2 ≤ q) :
    2*q ≤ beginInit q ∧ beginInit q < beginCopy q ∧ beginCopy q < 4*q := by
  unfold beginInit beginCopy span
  omega

theorem setup {c q u : Nat} (h : Form c q) (fits : c ≤ maxOld)
    (a : beginInit q ≤ u) (b : u < beginCopy q) :
    let n := nextSize c
    initStart q u < initEnd q u n ∧ initEnd q u n ≤ n ∧
    initEnd q u n - initStart q u ≤ 64 ∧
    initStart q u + 64 ≤ maxWord ∧
    (u+1 < beginCopy q → initEnd q u n = initStart q (u+1)) ∧
    (u+1 = beginCopy q → initEnd q u n = n) ∧ (u = beginInit q → initStart q u = 0) := by
  have big := (unit_exact h).2.2.2
  have size := (Epoch.allocation c).2.mp fits
  simp only [initEnd,initStart,beginInit,beginCopy,span] at *
  omega

theorem slice {c q u : Nat} (h : Form c q) (a : beginCopy q ≤ u) (b : u < 4*q) :
    copyStart q u < copyEnd q u c ∧ copyEnd q u c ≤ c ∧
    copyEnd q u c - copyStart q u ≤ 32 ∧ copyStart q u + 32 ≤ maxWord ∧
    (u+1 < 4*q → copyEnd q u c = copyStart q (u+1)) ∧
    (u+1 = 4*q → copyEnd q u c = c ∧ copyEnd q u c - copyStart q u ≤ 31) ∧
    (u = beginCopy q → copyStart q u = 0) := by
  unfold Form Epoch.limit at h
  simp only [copyStart,copyEnd,beginCopy,span] at *
  omega

theorem deadline {q c : Nat} (h : Form c q) :
    beginCopy q - beginInit q = span q ∧ 4*q - beginCopy q = span q ∧
    initEnd q (beginCopy q-1) (nextSize c) = nextSize c ∧
    copyEnd q (4*q-1) c = c ∧ 4*q = 2 * unitSize (nextSize c) := by
  have big := (unit_exact h).2.2.2
  unfold Form at h
  simp only [unitSize,initEnd,copyEnd,initStart,copyStart,beginInit,beginCopy,span] at *
  omega

-- Bounds count initialization or source visits and destination searches.
-- A single linear-probe search may still traverse a collision cluster.
def initWork (q u n : Nat) :=
  if beginInit q ≤ u ∧ u < beginCopy q then initEnd q u n - initStart q u else 0
def scanWork (q u c : Nat) :=
  if beginCopy q ≤ u then copyEnd q u c - copyStart q u else 0

theorem budget (q u c n : Nat) :
    initWork q u n ≤ 64 ∧ scanWork q u c ≤ 32 ∧
    (initWork q u n = 0 ∨ scanWork q u c = 0) ∧ scanWork q u c + 1 ≤ 33 := by
  unfold initWork scanWork initEnd copyEnd
  split <;> split <;> omega

end Inc

namespace Inc
open Project F_table_put CL

-- Stop fixes the actual circular probe destination uniquely. Choice only
-- makes the math total on arbitrary inputs outside the invariant.
open Classical in
noncomputable def locate (x : Buf) (k : Nat) :=
  if h : ∃ i, Stop x k i then h.choose else 0

theorem found {x : Buf} (k : Nat) (room : count x x.size < x.size) :
    Stop x k (locate x k) := by
  have ex := exists_stop k room
  rw [locate,dif_pos ex]
  exact ex.choose_spec

theorem unique {x : Buf} {k i : Nat} (room : count x x.size < x.size)
    (s : Stop x k i) : locate x k = i := stop_unique (found _ room) s

structure Pair where
  keys : Buf
  vals : Buf

def blank (n : Nat) : Pair := ⟨Buf.zero n,Buf.zero n⟩

noncomputable def add (p : Pair) (k v : Nat) : Pair :=
  let i := locate p.keys k
  ⟨p.keys.put i k,p.vals.put i v⟩

def Prefix (o : Obj) (n j : Nat) (p : Pair) :=
  Image o n j p.keys p.vals

variable {o : Obj} {p : Pair} {n a j k v i : Nat}

theorem start (o : Obj) (n : Nat) (fits : n ≤ maxWord/8) : Prefix o n 0 (blank n) := by
  refine ⟨rfl,rfl,?_,?_,ordered_zero _,count_zero _ _,?_⟩
  · simp [blank,Buf.zero,Buf.ok,fits]
  · simp [blank,Buf.zero,Buf.ok,fits]
  · simp [blank,Buf.zero,Entry]
    grind

theorem room (h : Prefix o n j p) (small : j < n) :
    count p.keys p.keys.size < p.keys.size := by
  rw [h.1,h.2.2.2.2.2.1]
  exact Nat.lt_of_le_of_lt (count_le _ _) small

noncomputable def advance (o : Obj) (j : Nat) (p : Pair) : Pair :=
  let key := o.f_keys.buf.data j
  if key = 0 then p else add p key (o.f_values.buf.data j)

theorem advance_ok (good : Good o) (bigger : o.f_cap < n)
    (valid : Prefix o n j p) (pos : j < o.f_cap) :
    Prefix o n (j+1) (advance o j p) := by
  have kj := Nat.lt_of_lt_of_eq pos good.2.1.symm
  have vj := Nat.lt_of_lt_of_eq pos good.2.2.1.symm
  simp only [advance]
  split
  · rename_i z
    exact skip valid z
  · rename_i nz
    have miss := missing valid good.2.2.2.2.2 kj nz
    have probe := found (o.f_keys.buf.data j) (room valid (by omega))
    have empty := probe.2.resolve_right (fun eq =>
      miss _ ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt probe) valid.1,eq,rfl⟩)
    exact copy_one valid (good.1.1.2.2 _ kj) (good.1.2.1.2.2 _ vj) nz probe empty miss

noncomputable def transfer (o : Obj) (p : Pair) (a : Nat) : Nat → Pair
  | 0 => p
  | d+1 => advance o (a+d) (transfer o p a d)

theorem transfer_ok (good : Good o) (bigger : o.f_cap < n)
    (img : Prefix o n a p) {d : Nat} (safe : a + d ≤ o.f_cap) :
    Prefix o n (a+d) (transfer o p a d) := by
  induction d with
  | zero => exact img
  | succ d ih => exact advance_ok good bigger (ih (by omega)) safe

-- An update outside the copied prefix cannot affect any prefix entry.
theorem after_count (x : Buf) (k : Nat) (b : j ≤ i) :
    count (x.put i k) j = count x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [count,count,Buf.put_other _ _ _ _ (by omega),ih (by omega)]

theorem outside (img : Prefix o n j p) (b : j ≤ i) (k v : Nat) :
    Prefix (wrote o i k v) n j p := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := img
  refine ⟨sx,sy,ox,oy,ord,by rw [num]; exact (after_count _ _ b).symm,?_⟩
  intro x y
  rw [pairs]
  simp only [Entry,wrote,changed]
  constructor
  · rintro ⟨nz,r,lt,key,val⟩
    exact ⟨nz,r,lt,by rw [Buf.put_other _ _ _ _ (by omega),key],
      by rw [Buf.put_other _ _ _ _ (by omega),val]⟩
  · rintro ⟨nz,r,lt,key,val⟩
    rw [Buf.put_other _ _ _ _ (by omega)] at key val
    exact ⟨nz,r,lt,key,val⟩

-- For a slot already behind the cursor, a direct write must also change
-- the shadow. This includes the first insertion into a scanned hole.
theorem prefix_write (good : Good o) (nz : k ≠ 0) (s : Stop o.f_keys.buf k i)
    (behind : i < j) (within : j ≤ o.f_cap) (v x y : Nat) :
    Entry (o.f_keys.buf.put i k) (o.f_values.buf.put i v) j x y ↔
    (x = k ∧ y = v) ∨ (x ≠ k ∧ Entry o.f_keys.buf o.f_values.buf j x y) := by
  constructor
  · rintro ⟨key,r,lt,e,f⟩
    by_cases eq : r = i
    · subst r
      rw [Buf.put_same] at e f
      exact .inl ⟨e.symm,f.symm⟩
    rw [Buf.put_other _ _ _ _ eq] at e f
    have rlt : r < o.f_keys.buf.size := Nat.lt_of_lt_of_eq (by omega) good.2.1.symm
    exact .inr ⟨fun same => eq (stop_key good.2.2.2.2.2 nz s rlt (e.trans same)),key,r,lt,e,f⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ne,nz',r,lt,e,f⟩)
    · exact ⟨nz,i,behind,Buf.put_same _ _ _,Buf.put_same _ _ _⟩
    have diff : r ≠ i := by
      intro same
      subst r
      exact s.2.elim (fun z => nz' (e.symm.trans z)) (fun old => ne (e.symm.trans old))
    exact ⟨nz',r,lt,(Buf.put_other _ _ _ _ diff).trans e,(Buf.put_other _ _ _ _ diff).trans f⟩

theorem inside (good : Good o) (nz : k ≠ 0) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (s : Stop o.f_keys.buf k i) (img : Prefix o n j p)
    (behind : i < j) (within : j ≤ o.f_cap) (bigger : o.f_cap < n) :
    Prefix (wrote o i k v) n j (add p k v) := by
  have seek := found k (room img (by omega))
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := img
  have same : p.keys.data (locate p.keys k) = 0 ↔ o.f_keys.buf.data i = 0 := by
    constructor
    · intro z
      apply s.2.resolve_right
      intro eq
      obtain ⟨_,r,lt,e,_⟩ := (pairs k _).mpr ⟨nz,i,behind,eq,rfl⟩
      rw [stop_key ord nz seek (by omega) e,z] at e
      exact nz e.symm
    · intro z
      apply seek.2.resolve_right
      intro eq
      obtain ⟨_,r,lt,e,_⟩ := (pairs k _).mp
        ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt seek) sx,eq,rfl⟩
      exact absent good nz s z _ ⟨nz,r,by omega,e,rfl⟩
  refine ⟨sx,sy,Buf.ok_put ox _ kw,Buf.ok_put oy _ vw,ordered_put ord nz seek,?_,?_⟩
  · simp only [wrote,changed,add,count_put behind nz,
      count_put (Nat.lt_of_lt_of_eq (stop_lt seek) sx) nz,num,same]
  · intro x y
    have h := entry_put (c:=p.vals) v x y ord nz seek
    rw [sx,pairs] at h
    exact h.trans (prefix_write good nz s behind within v x y).symm

end Inc

namespace Inc
open CL LF CM Project F_table_put

-- The private allocation is either absent, partly initialized (only its
-- zeroed length is meaningful), or ready for probing. Never read a raw pair.
inductive Draft where
  | idle
  | clearing (zeros : Nat)
  | moving (p : Pair)

inductive Phase (o : Obj) (q : Nat) : Draft → Prop
  | idle (low : o.f_used ≤ beginInit q) : Phase o q .idle
  | clearing (a : beginInit q < o.f_used) (b : o.f_used < beginCopy q) (fits : o.f_cap ≤ maxOld) :
      Phase o q (.clearing (initStart q o.f_used))
  | moving {p} (a : beginCopy q ≤ o.f_used) (fits : o.f_cap ≤ maxOld)
      (img : Prefix o (nextSize o.f_cap) (copyStart q o.f_used) p) :
      Phase o q (.moving p)

structure Valid (o : Obj) (d : Draft) : Prop where
  good : Good o
  phase : (o.f_cap = 0 ∧ d = .idle) ∨
    ∃ q, Form o.f_cap q ∧ Phase o q d

variable {o : Obj} {q i k v : Nat} {d : Draft}

theorem initial_valid : Valid Obj.empty .idle := ⟨good_empty,.inl ⟨rfl,rfl⟩⟩

theorem bounds (f : Form o.f_cap q) (g : Good o) : o.f_used < 4*q := by
  have h := (unit_exact f).2.1
  have := g.2.2.2.1
  unfold Form at f
  omega

theorem ready (phase : Phase o q d) (f : Form o.f_cap q) (a : beginCopy q ≤ o.f_used) :
    ∃ p, d = .moving p ∧ o.f_cap ≤ maxOld ∧
      Prefix o (nextSize o.f_cap) (copyStart q o.f_used) p := by
  have hi := windows q f.2.1
  cases phase with
  | idle | clearing => omega
  | moving _ fits img => exact ⟨_,rfl,fits,img⟩

theorem no_gap (phase : Phase o q d)
    (a : beginInit q ≤ o.f_used) (b : o.f_used < beginCopy q) :
    (d = .idle ∧ initStart q o.f_used = 0) ∨
      d = .clearing (initStart q o.f_used) := by
  cases phase with
  | idle lo => exact .inl ⟨rfl,by unfold initStart; omega⟩
  | clearing => exact .inr rfl
  | moving => omega

def warm (q u n : Nat) : Draft :=
  let stop := initEnd q u n
  if stop = n then .moving (blank n) else .clearing stop

theorem init_step (f : Form o.f_cap q) (fits : o.f_cap ≤ maxOld)
    (a : beginInit q ≤ o.f_used) (b : o.f_used < beginCopy q) (fresh : o.f_keys.buf.data i = 0) (k v : Nat) :
    Phase (wrote o i k v) q (warm q o.f_used (nextSize o.f_cap)) := by
  have end_ := setup f fits a b
  have count' : (wrote o i k v).f_used = o.f_used + 1 := by simp [wrote,fresh]
  have size := (unit_exact f).2.2.2
  simp only [warm]
  by_cases last : o.f_used + 1 = beginCopy q
  · rw [if_pos (end_.2.2.2.2.2.1 last)]
    apply Phase.moving (o := wrote o i k v) (q := q) (by omega) fits
    rw [show copyStart q (wrote o i k v).f_used = 0 by unfold copyStart; omega]
    exact start _ _ (double f fits).2
  · have short := end_.2.2.2.2.1 (by omega)
    have ne : initEnd q o.f_used (nextSize o.f_cap) ≠ nextSize o.f_cap := by
      rw [short]
      simp only [initStart,beginInit,beginCopy,span] at *
      omega
    rw [if_neg ne,short,← count']
    exact .clearing (by omega) (by omega) fits

open Classical in
noncomputable def mirrorPut (p : Pair) (i q u k v : Nat) : Pair :=
  if mirror i q u then add p k v else p

theorem mirror_test (i q u : Nat) : mirror i q u ↔ i < copyStart q u := by
  unfold mirror copyStart
  omega

theorem mirrored (g : Good o) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (nz : k ≠ 0) (s : Stop o.f_keys.buf k i) {p : Pair}
    (f : Form o.f_cap q) (a : beginCopy q ≤ o.f_used)
    (img : Prefix o (nextSize o.f_cap) (copyStart q o.f_used) p) :
    Prefix (wrote o i k v) (nextSize o.f_cap) (copyStart q o.f_used)
      (mirrorPut p i q o.f_used k v) := by
  have b := slice f a (bounds f g)
  have big := (unit_exact f).2.2.2
  have c := f.1
  unfold mirrorPut
  split
  · rename_i yes
    exact inside g nz kw vw s img yes.2 (by omega) (by omega)
  · rename_i no
    exact outside img (by rw [mirror_test] at no; omega) _ _

-- The operation commits at the old slot. Finish the mirror and next
-- chunk before releasing the lock to the next writer.
noncomputable def maintain (o : Obj) (d : Draft) (q i k v : Nat) : Draft :=
  let u := o.f_used
  let n := nextSize o.f_cap
  if beginCopy q ≤ u then
    let p := match d with
      | .moving x => x
      | _ => blank 0 -- unreachable by ready
    let paired := mirrorPut p i q u k v
    let a := copyStart q u
    .moving (if o.f_keys.buf.data i = 0 then
      transfer (wrote o i k v) paired a (copyEnd q u o.f_cap - a) else paired)
  else if o.f_keys.buf.data i = 0 ∧ beginInit q ≤ u then warm q u n else d

theorem maintained (phase : Phase o q d) (g : Good o) (f : Form o.f_cap q)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0) (s : Stop o.f_keys.buf k i)
    (space_ : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap/2)
    (reserved : o.f_keys.buf.data i = 0 → o.f_used = beginInit q → o.f_cap ≤ maxOld) :
    Phase (wrote o i k v) q (maintain o d q i k v) := by
  have fits := (unit_exact f).2.1
  have qpos := f.2.1
  simp only [maintain]
  split
  · rename_i a
    obtain ⟨p,eq,ok,img⟩ := ready phase f a
    subst d
    have pair := mirrored g kw vw nz s f a img
    have gs := (written g nz kw vw s space_).1
    have sl := slice f a (bounds f g)
    have cap := f.1
    have big := (unit_exact f).2.2.2
    have used : (wrote o i k v).f_used =
      o.f_used + if o.f_keys.buf.data i = 0 then 1 else 0 := rfl
    apply Phase.moving (o := wrote o i k v) (q := q) (by split at used <;> omega) ok
    split
    · rename_i z
      have last := space_ z
      have end_ := sl.2.2.2.2.1 (by omega)
      rw [if_pos z] at used
      have eq' : copyStart q (wrote o i k v).f_used =
          copyStart q o.f_used + (copyEnd q o.f_used o.f_cap - copyStart q o.f_used) := by
        rw [used]; omega
      rw [eq']
      exact transfer_ok gs (show (wrote o i k v).f_cap < nextSize o.f_cap from
        show o.f_cap < nextSize o.f_cap by omega) pair (by change _ ≤ o.f_cap; omega)
    · rename_i z
      rw [if_neg z,Nat.add_zero] at used
      rw [used]
      exact pair
  · rename_i low
    split
    · rename_i new_
      have ok : o.f_cap ≤ maxOld := by
        cases phase with
        | idle => exact reserved new_.1 (by omega)
        | clearing _ _ h | moving _ h _ => exact h
      exact init_step f ok new_.2 (by omega) new_.1 k v
    · rename_i no
      have used : (wrote o i k v).f_used =
          o.f_used + if o.f_keys.buf.data i = 0 then 1 else 0 := rfl
      cases phase with
      | idle => exact .idle (by split at used <;> omega)
      | moving => omega
      | clearing a b fits =>
        have same : (wrote o i k v).f_used = o.f_used := by split at used <;> omega
        rw [← same]
        exact .clearing (by omega) (by omega) fits
end Inc

namespace Inc
open CL Project F_table_put CM LF

variable {o : Obj} {d : Draft} {q k v n : Nat} {p : Pair}

noncomputable def installKey (o : Obj) (p : Pair) (k v : Nat) : Obj :=
  wrote (replaced o (nextSize o.f_cap) p.keys p.vals) (locate p.keys k) k v

-- After the final chunk the entire old map is present. Prove that adding
-- the triggering key has room and changes exactly its own mapping.
theorem finish (g : Good o) (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0)
    (fits : o.f_cap ≤ maxOld) (miss : Missing o k)
    (img : Prefix o (nextSize o.f_cap) o.f_cap p) :
    let t := installKey o p k v
    Good t ∧ Updated o t k v ∧ t.f_cap = nextSize o.f_cap ∧ t.f_used = o.f_used + 1 := by
  let n := nextSize o.f_cap
  let r := replaced o n p.keys p.vals
  have big : o.f_cap < n := by unfold n nextSize; split <;> omega
  have fit : n ≤ maxWord := by have := (Epoch.allocation _).2.mp fits; unfold n; omega
  obtain ⟨sx,sy,ox,oy,ord,num,entries⟩ := img
  have space_ : o.f_used < n / 2 := by
    have := g.2.2.2.1
    unfold n nextSize
    split <;> omega
  have good : Good r := by
    refine ⟨⟨Heap.installed_ok _ ox (by omega),Heap.installed_ok _ oy (by omega),fit,g.1.2.2.2⟩,
      sx,sy,Nat.le_of_lt space_,num.trans g.2.2.2.2.1,ord⟩
  have equiv : ∀ x y, Maps r x y ↔ Maps o x y := entries
  have stop : Stop r.f_keys.buf k (locate p.keys k) := found _ (space good (by
    change n ≠ 0; omega))
  have empty : r.f_keys.buf.data (locate p.keys k) = 0 := by
    apply stop.2.resolve_right
    intro e
    exact miss _ ((equiv _ _).mp ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt stop) good.2.1,e,rfl⟩)
  obtain ⟨ok,update⟩ := written good nz kw vw stop (fun _ => space_)
  refine ⟨ok,?_,rfl,?_⟩
  · intro x y
    exact (update x y).trans (by rw [equiv])
  · change (wrote r (locate p.keys k) k v).f_used = r.f_used + 1
    simp [wrote,empty]

noncomputable def finalPair (o : Obj) (d : Draft) (q : Nat) :=
  let a := copyStart q o.f_used
  let prev := match d with
    | .moving p => p
    | _ => blank 0 -- unreachable at the cutover
  transfer o prev a (copyEnd q o.f_used o.f_cap - a)

theorem complete (phase : Phase o q d) (f : Form o.f_cap q) (g : Good o)
    (last : o.f_used = 4*q-1) :
    o.f_cap ≤ maxOld ∧ Prefix o (nextSize o.f_cap) o.f_cap (finalPair o d q) := by
  have sq := windows q f.2.1
  obtain ⟨p,rfl,ok,img⟩ := ready phase f (by omega)
  have sl := slice f (show beginCopy q ≤ o.f_used by omega) (bounds f g)
  have end_ := (sl.2.2.2.2.2.1 (by omega)).1
  have cap := f.1
  have big := (unit_exact f).2.2.2
  have eq : copyStart q o.f_used + (copyEnd q o.f_used o.f_cap - copyStart q o.f_used)
      = o.f_cap := by omega
  have done := transfer_ok g (show o.f_cap < nextSize o.f_cap by omega) img (Nat.le_of_eq eq)
  rw [eq] at done
  exact ⟨ok,done⟩

structure State where
  root : Obj
  draft : Draft

-- 'allow' combines the outcome of any directory and segment allocations
-- on this call. A failure leaves both the draft and the published root intact.
noncomputable def put (o : Obj) (d : Draft) (k v : Nat) (allow : Bool) : Bool × State :=
  if k = 0 then (false,⟨o,d⟩)
  else if o.f_cap = 0 then
    if allow then (true,⟨installKey o (blank 15) k v,.idle⟩) else (false,⟨o,d⟩)
  else
    let q := unitSize o.f_cap
    let i := locate o.f_keys.buf k
    let fresh := o.f_keys.buf.data i = 0
    if fresh ∧ beginInit q ≤ o.f_used ∧ o.f_used < beginCopy q ∧
       offset (initStart q o.f_used) = 0 ∧ (o.f_cap > maxOld ∨ allow = false) then (false,⟨o,d⟩)
    else if fresh ∧ o.f_used = 4*q-1 then
      (true,⟨installKey o (finalPair o d q) k v,.idle⟩)
    else (true,⟨wrote o i k v,maintain o d q i k v⟩)

def Refines (o : Obj) (d : Draft) (k v : Nat) (out : Bool × State) : Prop :=
  Valid out.2.root out.2.draft ∧ (∃ grant, Publish o k v grant out.1 out.2.root) ∧
  (out.1 = false → out.2 = ⟨o,d⟩)

theorem first (g : Good o) (z : o.f_cap = 0) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (nz : k ≠ 0) (d : Draft) :
    Refines o d k v (true,⟨installKey o (blank 15) k v,.idle⟩) := by
  have miss : Missing o k := by
    rintro _ ⟨_,i,h,_⟩
    omega
  have used : o.f_used = 0 := by have := g.2.2.2.1; omega
  have img : Prefix o (nextSize o.f_cap) o.f_cap (blank 15) := by
    rw [z]; exact start o 15 (by decide)
  obtain ⟨ok,change,sz,cnt⟩ := finish g kw vw nz (by omega) miss img
  have cap : (installKey o (blank 15) k v).f_cap = 15 := by rw [sz,z]; rfl
  refine ⟨⟨ok,.inr ⟨2,?_,.idle (by dsimp [beginInit,span]; omega)⟩⟩,
    ⟨true,.grow nz ⟨miss,by omega⟩ (by omega) rfl ⟨ok,change⟩ sz⟩,by simp⟩
  change Form (installKey o (blank 15) k v).f_cap 2
  rw [cap]
  unfold Form Epoch.limit maxWord
  omega

theorem cutover (phase : Phase o q d) (f : Form o.f_cap q) (g : Good o)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0)
    (miss : Missing o k) (last : o.f_used = 4*q-1) :
    Refines o d k v (true,⟨installKey o (finalPair o d q) k v,.idle⟩) := by
  obtain ⟨fits,all⟩ := complete phase f g last
  obtain ⟨ok,change,sz,cnt⟩ := finish g kw vw nz fits miss all
  have qq := f.2.1
  have win := windows (2*q) (by omega)
  have cap := (unit_exact f).2.1
  refine ⟨⟨ok,.inr ⟨2*q,?_,.idle (by dsimp; omega)⟩⟩,
    ⟨true,.grow nz ⟨miss,by omega⟩ fits rfl ⟨ok,change⟩ sz⟩,by simp⟩
  exact (double f fits).1

theorem put_refines (valid : Valid o d) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (allow : Bool) : Refines o d k v (put o d k v allow) := by
  have g := valid.good
  unfold put
  split
  · rename_i z
    exact ⟨valid,⟨false,.zero z⟩,fun _ => rfl⟩
  rename_i nz
  split
  · rename_i z
    split
    · exact first g z kw vw nz d
    · have miss : Missing o k := by rintro _ ⟨_,i,h,_⟩; omega
      exact ⟨valid,⟨false,.denied miss (.inr rfl)⟩,fun _ => rfl⟩
  rename_i pos
  obtain ⟨q,f,phase⟩ := valid.phase.resolve_left (fun h => pos h.1)
  have stop := found k (space g pos)
  have half := (unit_exact f).2.1
  have lim := bounds f g
  simp only [(unit_exact f).1]
  split
  · rename_i h
    exact ⟨valid,⟨allow,.denied (absent g nz stop h.1) h.2.2.2.2⟩,fun _ => rfl⟩
  rename_i permitted
  split
  · rename_i last
    exact cutover phase f g kw vw nz (absent g nz stop last.1) last.2
  rename_i ordinary
  have room_ : o.f_keys.buf.data (locate o.f_keys.buf k) = 0 → o.f_used < o.f_cap/2 := by
    intro h
    have ne : o.f_used ≠ 4*q-1 := fun eq => ordinary ⟨h,eq⟩
    omega
  have reserved : o.f_keys.buf.data (locate o.f_keys.buf k) = 0 →
      o.f_used = beginInit q → o.f_cap ≤ maxOld := by
    intro fresh eq
    have win := windows q f.2.1
    exact Nat.le_of_not_gt (fun bad => permitted ⟨fresh,by omega,by omega,
      by simp [eq,initStart,offset],.inl bad⟩)
  exact ⟨⟨(written g nz kw vw stop room_).1,.inr ⟨q,f,
    maintained phase g f kw vw nz stop room_ reserved⟩⟩,
    ⟨allow,.store nz stop room_⟩,by simp⟩

end Inc

namespace Inc
open CL Project F_table_put CM LF

-- At stable shard boundaries the private generation, if any,
-- has the next distinct capacity. It is outside the collector's chain.
def privateCaps (s : State) : List Nat :=
  match s.draft with
  | .idle => []
  | _ => [nextSize s.root.f_cap]

def reserved (o : Obj) (u : Nat) :=
  if beginInit (unitSize o.f_cap) < u then [nextSize o.f_cap] else []

theorem private_exact {s : State} (h : Valid s.root s.draft) :
    privateCaps s = reserved s.root s.root.f_used := by
  obtain ⟨o,d⟩ := s
  rcases h.phase with ⟨z,empty⟩ | ⟨q,f,phase⟩
  · have n := h.good.2.2.2.1
    simp only at z empty n
    subst d
    simp only [privateCaps,reserved]
    rw [if_neg (by omega)]
  · simp only at f phase
    simp only [reserved,(unit_exact f).1]
    have := windows q f.2.1
    cases phase with
    | idle lo => rw [if_neg (by omega)]; rfl
    | clearing a _ _ => rw [if_pos a]; rfl
    | moving => rw [if_pos (by omega)]; rfl

theorem rollback_exact {o : Obj} {d : Draft} {k v : Nat}
    (h : Valid o d) (kw : k ≤ maxWord) (vw : v ≤ maxWord) (allow : Bool)
    (failed : (put o d k v allow).1 = false) : (put o d k v allow).2 = ⟨o,d⟩ :=
  (put_refines h kw vw allow).2.2 failed

-- Between stable states a successful direct write may acquire a successor
-- at the start of initialization. Later segments extend this same directory.
theorem reserve_once (o : Obj) (u : Nat) :
    reserved o (u+1) =
      (if u = beginInit (unitSize o.f_cap) then [nextSize o.f_cap] else []) ++ reserved o u := by
  unfold reserved
  by_cases eq : u = beginInit (unitSize o.f_cap)
  · rw [if_pos eq,if_pos (by omega),if_neg (by omega)]; rfl
  rw [if_neg eq,List.nil_append]
  by_cases lt : beginInit (unitSize o.f_cap) < u
  · rw [if_pos lt,if_pos (by omega)]
  rw [if_neg lt,if_neg (by omega)]

theorem transfer_ownership {o t : Obj} {d e : Draft} {k v : Nat} {allow : Bool}
    (before : Valid o d) (after : Valid t e) (nz : 0 < o.f_cap)
    (pub : Publish o k v allow true t) (changed : t.f_cap ≠ o.f_cap)
    (cnt : t.f_used = o.f_used + 1) :
    privateCaps ⟨o,d⟩ = [t.f_cap] ∧ privateCaps ⟨t,e⟩ = [] := by
  obtain ⟨q,f,_⟩ := before.phase.resolve_left (by intro h; omega)
  have lo := f.2.1
  have hi := bounds f before.good
  have size := (unit_exact f).2.1
  have clock := (deadline f).2.2.2.2
  have win := windows q lo
  have nextWin := windows (unitSize (nextSize o.f_cap)) (by omega)
  rw [private_exact before,private_exact after]
  change reserved o o.f_used = [t.f_cap] ∧ reserved t t.f_used = []
  cases pub with
  | store => exact False.elim (changed rfl)
  | grow _ need _ _ _ new =>
    have := need.2
    unfold reserved
    rw [(unit_exact f).1,new,if_pos (by omega),if_neg (by omega)]
    exact ⟨rfl,rfl⟩

-- Epoch.cost is a logical weight. Physical byte counts are proved separately.
-- Include the private capacity in the accounting for exclusive teardown.
-- No published or already released identity can alias it on this shard.
theorem teardown {n : Nat} {w : World n} {m : Epoch.Meter w} {bus : Epoch.Bus}
    {i t : Nat} {b : Epoch.Book} {d : Draft} (ledger : Epoch.Ledger m bus i t b)
    (h : Valid (w.tables t i) d) :
    let c := w.cap i t
    let pending := privateCaps ⟨w.tables t i,d⟩
    (pending ++ Epoch.allCaps c b).Nodup ∧
    (pending ++ Epoch.allCaps c b).length = Epoch.publications w i t + pending.length ∧
    Epoch.bytes (pending ++ Epoch.live c b) ≤ 2 * Epoch.cost c + 176 + Epoch.cost (nextSize c) := by
  obtain ⟨ids,len,_⟩ := Epoch.destroy_exact ledger
  have bound := (Epoch.storage ledger).1
  have big : w.cap i t < nextSize (w.cap i t) := by unfold nextSize; split <;> omega
  have ne : nextSize (w.cap i t) ∉ Epoch.allCaps (w.cap i t) b := by
    intro mem
    have lt := ((Epoch.identities w i t).2.2.1 _ ((Epoch.accounted ledger).mem_iff.mp mem)).2
    omega
  dsimp only
  rw [private_exact h]
  unfold reserved
  have add : ∀ x xs, Epoch.bytes (x :: xs) = Epoch.cost x + Epoch.bytes xs := by simp [Epoch.bytes]
  split
  · simp only [List.singleton_append,List.nodup_cons,List.length_cons,List.length_nil,add]
    exact ⟨⟨ne,ids⟩,by omega,by change Epoch.cost (nextSize (w.cap i t)) + _ ≤ _; omega⟩
  · simp only [List.nil_append,List.length_nil,Nat.add_zero]
    exact ⟨ids,len,by omega⟩

abbrev Row := Nat → State

def visible (s : Row) : Tables := fun j => (s j).root

-- One cut for a scalar write under a shard lock. The post-state includes
-- private work that no reader can observe. Other shards may interleave.
inductive Action (n : Nat) (s : Row) : Option (Op × Reply) → Row → Prop
  | idle : Action n s none s
  | write {k v : Nat} (valid : (Op.put k v).valid) (allow : Bool) :
      Action n s (some (.put k v,.put (put (s (k%n)).root (s (k%n)).draft k v allow).1))
        (CM.set s (k%n) (put (s (k%n)).root (s (k%n)).draft k v allow).2)

structure Machine (n : Nat) where
  rows : Nat → Row
  events : Nat → Option (Op × Reply)
  init : rows 0 = fun _ => ⟨Obj.empty,.idle⟩
  step : ∀ t, Action n (rows t) (events t) (rows (t+1))

variable {n : Nat} {s z : Row} {act : Option (Op × Reply)}

theorem projects (a : Action n s act z) (ok : ∀ i, Valid (s i).root (s i).draft) :
    (∀ i, Valid (z i).root (z i).draft) ∧ Tick n (visible s) act (visible z) := by
  cases a with
  | idle => exact ⟨ok,.idle⟩
  | @write k v valid allow =>
    have proof := put_refines (ok (k%n)) valid.1 valid.2 allow
    obtain ⟨grant,h⟩ := proof.2.1
    have p := proof.1
    constructor
    · intro i
      by_cases eq : i = k%n
      · simpa [CM.set,eq] using p
      · simpa [CM.set,eq] using ok i
    · have proj (x : State) : visible (CM.set s (k%n) x) =
          CM.set (visible s) (k%n) x.root := by
        funext j
        by_cases eq : j = k%n <;> simp [visible,CM.set,eq]
      rw [proj]
      exact Tick.write valid (allow:=grant) h

theorem Machine.valid (a : Machine n) (t : Nat) : ∀ i, Valid (a.rows t i).root (a.rows t i).draft := by
  induction t with
  | zero => rw [a.init]; exact fun _ => initial_valid
  | succ t ih => exact (projects (a.step t) ih).1

def Machine.world (a : Machine n) : World n where
  tables t := visible (a.rows t)
  op := a.events
  init := by rw [a.init]; rfl
  step t := (projects (a.step t) (a.valid t)).2


-- The public history/lifetime argument is instantiated on the projection
-- of the concrete incremental transition, including failed early reserves.
theorem verified {a : Machine n} {m : Epoch.Meter a.world} {bus : Epoch.Bus}
    {p : Epoch.Ticket m bus} {root last : Nat}
    {log : List Event} {calls : World.Calls} {id k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : World.History a.world last calls log) (pending : calls id = .pending start (.get k old))
    (began : start ≤ root) (ordered : World.OrderedLoads offset)
    (actual : a.world.cRead k old root offset = some (d,r)) (finish_ : root + offset d ≤ last)
    (guard : p.held root (root + offset d)) :
    d ≤ a.world.cap (k%n) root ∧ Linearizable (log ++ [.reply id r]) (a.world.state last) ∧
    ∀ u b, root ≤ u → u ≤ root + offset d → Epoch.Ledger m bus (k%n) u b →
      0 < a.world.cap (k%n) root →
      let c := a.world.cap (k%n) u
      let private_ := privateCaps (a.rows u (k%n))
      (Epoch.live c b).count (a.world.cap (k%n) root) = 1 ∧
      (b.paid.map Epoch.Old.cap).count (a.world.cap (k%n) root) = 0 ∧
      (private_ ++ Epoch.allCaps c b).Nodup ∧
      Epoch.bytes (private_ ++ Epoch.live c b) ≤ 2 * Epoch.cost c + 176 + Epoch.cost (nextSize c) := by
  obtain ⟨bound,lin,lifetime⟩ := Epoch.verified width hist pending began ordered actual finish_ guard
  refine ⟨bound,lin,?_⟩
  intro u b after before ledger pos
  obtain ⟨live,notFreed,_⟩ := lifetime u b after before ledger pos
  have separate := teardown ledger (d := (a.rows u (k%n)).draft) (a.valid u (k%n))
  exact ⟨live,notFreed,separate.1,separate.2.2⟩

end Inc

namespace Inc
open CL Project CM LF F_table_put

-- Only the first 'blocks z' entries of a directory may be read, where
-- z is the number of cells initialized so far. A short tail has no padding.
def directory (c : Nat) := 32 + 8 * blocks c
def backing (c z : Nat) := min c (1024 * blocks z)
def footprint (c z : Nat) := directory c + 16 * backing c z

theorem alloc_bounds {c : Nat} (h : c ≤ Epoch.limit) :
    ((maxWord - 32) / 16 - 1) / 2 = maxOld ∧ c + 1023 ≤ maxWord ∧
    32 ≤ directory c ∧ directory c ≤ maxWord ∧ blocks c ≤ maxWord := by
  unfold Epoch.limit maxWord at h
  unfold directory blocks maxOld maxWord
  omega

theorem address {c z i : Nat} (lt : i < z) (bound : z ≤ c) :
    block i < blocks z ∧ blocks z ≤ blocks c ∧ offset i < cells c (block i * 1024) ∧
    16 * cells c (block i * 1024) ≤ 16384 ∧ block i * 1024 + offset i = i := by
  unfold block blocks offset cells
  omega

theorem unique_address (i j : Nat) :
    (block i = block j ∧ offset i = offset j) ↔ i = j := by
  unfold block offset
  omega

-- Representation applies to either key or value words. Values outside
-- the initialized prefix are unspecified. Only address-bounded reads count.
abbrev Parts := Nat → Nat → Nat
def flatten (c : Nat) (p : Parts) : Buf := ⟨c,fun i => p (block i) (offset i)⟩
def storePart (p : Parts) (i x : Nat) : Parts :=
  CM.set p (block i) (CM.set (p (block i)) (offset i) x)

theorem store_refines (c : Nat) (p : Parts) (i x : Nat) :
    flatten c (storePart p i x) = (flatten c p).put i x := by
  unfold flatten Buf.put storePart CM.set
  congr 1
  funext j
  by_cases b : block j = block i
  · simp [b,← unique_address j i]
  · simp [b,← unique_address j i]

theorem aligned (q u : Nat) : initStart q u % 64 = 0 := by
  unfold initStart
  omega

theorem attach_step {a c : Nat} (ok : a < c) (multiple : a % 64 = 0) :
    let stop := min (a+64) c
    blocks stop = blocks a + (if offset a = 0 then 1 else 0) ∧
    (offset a = 0 → block a = blocks a ∧ block a < blocks c) ∧
    (offset a ≠ 0 → block a < blocks a) ∧
    (∀ j, a ≤ j → j < stop → block j = block a) := by
  unfold blocks offset block
  dsimp only
  refine ⟨?_,by omega,by omega,fun j lo hi => ?_⟩
  · split <;> omega
  · omega

theorem overhead {z c : Nat} (le : z ≤ c) :
    directory c + 16*z ≤ footprint c z ∧
    footprint c z < directory c + 16*z + 16384 ∧
    footprint c c = directory c + 16*c := by
  unfold footprint backing blocks
  omega

theorem part_sum (c n : Nat) :
    ((List.range n).map (fun j => cells c (j*1024))).sum = min c (1024*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,ih]
    simp only [List.map_singleton,List.sum_cons,List.sum_nil,cells]
    omega


-- At a stable cut, identify each allocation by its shard-local capacity
-- and index. The directory (none) is the last release in dispose.
abbrev Allocation := Nat × Option Nat
def dispose (c z : Nat) : List Allocation :=
  (List.range (blocks z)).map (fun j => (c,some j)) ++ [(c,none)]

theorem dispose_iff (c z t : Nat) (j : Option Nat) :
    (t,j) ∈ dispose c z ↔ t = c ∧ (∀ i, j = some i → i < blocks z) := by
  cases j <;> simp [dispose] <;> grind

theorem dispose_once (c z : Nat) : (dispose c z).Nodup := by
  unfold dispose
  apply List.nodup_append.mpr
  refine ⟨?_,by simp,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    simpa [List.Nodup,Ne] using (List.nodup_range (n:=blocks z))
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp at hb
    simp [hb]

def releases (z : Nat → Nat) (xs : List Nat) :=
  xs.flatMap fun c => dispose c (z c)

theorem releases_once (z : Nat → Nat) {xs : List Nat} (h : xs.Nodup) :
    (releases z xs).Nodup := by
  induction xs with
  | nil => simp [releases]
  | cons c xs ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨dispose_once c _,ih hd,?_⟩
    rintro ⟨t,j⟩ ha _ hb rfl
    obtain ⟨u,mem,live⟩ := List.mem_flatMap.mp hb
    have eq := ((dispose_iff _ _ _ _).mp ha).1
    have eq' := ((dispose_iff _ _ _ _).mp live).1
    exact ne (by rwa [← eq,eq'])


def initialized (s : State) : Nat :=
  match s.draft with
  | .idle => 0
  | .clearing z => z
  | .moving _ => nextSize s.root.f_cap

theorem cursor {o : Obj} {q : Nat} {d : Draft} (f : Form o.f_cap q) (ph : Phase o q d) :
    initialized ⟨o,d⟩ = min (initStart q o.f_used) (nextSize o.f_cap) := by
  have big := (unit_exact f).2.2.2
  cases ph with
  | idle lo => simp [initialized,initStart,Nat.sub_eq_zero_of_le lo]
  | clearing a b fits =>
    have h := setup f fits (Nat.le_of_lt a) b
    simp only [initialized]
    omega
  | moving a _ _ =>
    simp only [initialized,initStart,beginInit,beginCopy,span] at *
    omega

-- The attachment counter is derived from the same committed count as the
-- logical cursor. On a successful warm-up step it increases exactly when
-- the next malloc is required. No second segment can be touched.
theorem attach_refines {o : Obj} {q i k v : Nat} {d : Draft} (f : Form o.f_cap q)
    (ph : Phase o q d) (fits : o.f_cap ≤ maxOld)
    (a : beginInit q ≤ o.f_used) (b : o.f_used < beginCopy q) :
    let n := nextSize o.f_cap
    let old := initialized ⟨o,d⟩
    let z := initialized ⟨wrote o i k v,warm q o.f_used n⟩
    old = initStart q o.f_used ∧ z = initEnd q o.f_used n ∧
    blocks z = blocks old + (if offset old = 0 then 1 else 0) ∧
    ∀ j, old ≤ j → j < z → block j = block old ∧ block j < blocks z ∧
      offset j < cells n (block j * 1024) := by
  have steps := setup f fits a b
  have lt : initStart q o.f_used < nextSize o.f_cap := by omega
  have old := (cursor f ph).trans (Nat.min_eq_left (Nat.le_of_lt lt))
  have z : initialized ⟨wrote o i k v,warm q o.f_used (nextSize o.f_cap)⟩ =
      initEnd q o.f_used (nextSize o.f_cap) := by
    simp only [warm]
    split
    · rename_i eq
      exact eq.symm
    · rfl
  have st := attach_step lt (aligned q o.f_used)
  dsimp only
  rw [old,z]
  refine ⟨rfl,rfl,st.1,?_⟩
  intro j low hi
  have adr := address hi steps.2.1
  exact ⟨st.2.2.2 j low hi,adr.1,adr.2.2.1⟩

-- The first malloc can leave a temporary directory. On a segment denial
-- dispose of just that header, retaining every previously acquired part.
def attempt (c a : Nat) (dir part : Bool) : List Allocation × List Allocation :=
  let newDir : List Allocation := if a = 0 ∧ dir then [(c,none)] else []
  if a = 0 ∧ !dir then ([],[])
  else if part then (newDir ++ [(c,some (block a))],[])
  else (newDir,newDir)

theorem failure_balanced (c a : Nat) (dir part : Bool)
    (failed : (a = 0 ∧ dir = false) ∨ part = false) :
    (attempt c a dir part).1 = (attempt c a dir part).2 ∧
    (a ≠ 0 → (attempt c a dir part).2 = []) := by
  by_cases z : a = 0 <;> cases dir <;> cases part <;> simp_all [attempt]

theorem denial {o : Obj} {d : Draft} {k v : Nat} (h : Valid o d)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0) (pos : o.f_cap ≠ 0)
    (fresh : o.f_keys.buf.data (locate o.f_keys.buf k) = 0)
    (a : beginInit (unitSize o.f_cap) ≤ o.f_used)
    (b : o.f_used < beginCopy (unitSize o.f_cap))
    (edge : offset (initStart (unitSize o.f_cap) o.f_used) = 0) :
    put o d k v false = (false,⟨o,d⟩) ∧
    Refines o d k v (put o d k v false) := by
  refine ⟨?_,put_refines h kw vw false⟩
  simp [put,nz,pos,fresh,a,b,edge]

def fill (s : State) (c : Nat) :=
  if c = nextSize s.root.f_cap then initialized s else c

def requested (z : Nat → Nat) (xs : List Nat) :=
  (xs.map fun c => footprint c (z c)).sum

-- Charge at most a 1/2048 fractional overhead plus 16 bytes per
-- generation against the inherited contiguous-layout reference weight.
theorem requested_bound (z : Nat → Nat) (xs : List Nat) :
    2048 * requested z xs ≤ 2049 * Epoch.bytes xs + 32768 * xs.length := by
  induction xs with
  | nil => simp [requested,Epoch.bytes]
  | cons c cs ih =>
    have one : 2048 * footprint c (z c) ≤ 2049 * Epoch.cost c + 32768 := by
      unfold footprint directory backing Epoch.cost blocks
      omega
    simp only [requested,Epoch.bytes,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Include paid allocations in the uniqueness proof, but charge only
-- current, waiting and unfinished allocations to live requested bytes.
theorem physical {n : Nat} {w : World n} {m : Epoch.Meter w} {bus : Epoch.Bus}
    {i t : Nat} {b : Epoch.Book} {d : Draft} (ledger : Epoch.Ledger m bus i t b)
    (h : Valid (w.tables t i) d) :
    let c := w.cap i t
    let s : State := ⟨w.tables t i,d⟩
    let all_ := privateCaps s ++ Epoch.allCaps c b
    let live := privateCaps s ++ Epoch.live c b
    (releases (fill s) all_).Nodup ∧
    (∀ u ∈ Epoch.issued w i t, ∀ j, (u,j) ∈ releases (fill s) all_ ↔
      ∀ x, j = some x → x < blocks u) ∧
    2048 * requested (fill s) live ≤
      2049 * (2 * Epoch.cost c + 176 + Epoch.cost (nextSize c)) + 32768 * 57 := by
  dsimp only
  have te := teardown ledger h
  refine ⟨releases_once _ te.1,?_,?_⟩
  · intro u hu j
    have le := ((Epoch.identities w i t).2.2.1 u hu).2
    have big : w.cap i t < nextSize (w.cap i t) := by unfold nextSize; split <;> omega
    have full : fill ⟨w.tables t i,d⟩ u = u := if_neg (show u ≠ nextSize (w.cap i t) by omega)
    have mem := (Epoch.accounted ledger).mem_iff.mpr hu
    constructor
    · intro entry
      obtain ⟨x,_,key⟩ := List.mem_flatMap.mp entry
      obtain ⟨eq,ok⟩ := (dispose_iff _ _ _ _).mp key
      subst x
      rwa [full] at ok
    · intro ok
      apply List.mem_flatMap.mpr
      exact ⟨u,List.mem_append_right _ mem,(dispose_iff _ _ _ _).mpr ⟨rfl,by rwa [full]⟩⟩
  · have est := requested_bound (fill ⟨w.tables t i,d⟩)
        (privateCaps ⟨w.tables t i,d⟩ ++ Epoch.live (w.cap i t) b)
    have lim := (Epoch.storage ledger).2.1
    have size := te.2.2
    have extra : (privateCaps ⟨w.tables t i,d⟩).length ≤ 1 := by cases d <;> simp [privateCaps]
    rw [List.length_append] at est
    omega


-- Model the actual acquisition order, independent of the order used by
-- dispose. At offset zero, obtain a new segment, and a header only at zero.
def owned (c z : Nat) := if z = 0 then [] else dispose c z

theorem acquired {a c : Nat} (lt : a < c) (al : a % 64 = 0) :
    let stop := min (a+64) c
    let got := if offset a = 0 then (attempt c a true true).1 else []
    (owned c a ++ got).Perm (owned c stop) := by
  have pos : min (a+64) c ≠ 0 := by omega
  have step := attach_step lt al
  have count := step.1
  dsimp only
  unfold owned
  rw [if_neg pos]
  by_cases edge : offset a = 0
  · rw [if_pos edge] at count
    rw [if_pos edge]
    have index := (step.2.1 edge).1
    simp only [dispose,count,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
    by_cases first : a = 0
    · subst a
      change [(c,none),(c,some 0)].Perm [(c,some 0),(c,none)]
      exact List.Perm.swap _ _ _
    · simp only [if_neg first,attempt,first,false_and,if_false,if_true,List.nil_append,
        List.append_assoc,index]
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  · have nonzero : a ≠ 0 := by intro z; simp [z,offset] at edge
    rw [if_neg edge] at count
    simp [edge,nonzero,dispose,count]

def charge (p : Allocation) : Nat :=
  match p.2 with
  | none => directory p.1
  | some j => 16 * cells p.1 (j*1024)

theorem charged (c z : Nat) :
    ((dispose c z).map charge).sum = footprint c z := by
  have total (n : Nat) : ((List.range n).map (fun j => 16*cells c (j*1024))).sum =
      16 * min c (1024*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append_nat,ih]
      simp only [List.map_singleton,List.sum_cons,List.sum_nil,cells]
      omega
  simp only [dispose,List.map_append,List.sum_append_nat,List.map_singleton,List.sum_cons,
    List.sum_nil,List.map_map,Function.comp_def,charge]
  rw [total]
  unfold footprint backing
  omega

theorem total_charge (z : Nat → Nat) (xs : List Nat) :
    ((releases z xs).map charge).sum = requested z xs := by
  induction xs with
  | nil => simp [releases,requested]
  | cons c cs ih =>
    change (((dispose c (z c)) ++ releases z cs).map charge).sum = _
    rw [List.map_append,List.sum_append_nat,charged,ih]
    simp [requested]

theorem pending_release {s : State} (h : Valid s.root s.draft) :
    releases (fill s) (privateCaps s) = owned (nextSize s.root.f_cap) (initialized s) := by
  obtain ⟨o,d⟩ := s
  rcases h.phase with ⟨_,empty⟩ | ⟨q,f,ph⟩
  · simp only at empty
    subst d
    rfl
  · simp only at f ph
    cases ph with
    | idle => rfl
    | clearing a _ _ =>
      have pos : initStart q o.f_used ≠ 0 := by unfold initStart; omega
      simp [owned,releases,privateCaps,initialized,fill,pos]
    | moving =>
      have pos : nextSize o.f_cap ≠ 0 := by unfold nextSize; split <;> omega
      simp [owned,releases,privateCaps,initialized,fill,pos]

end Inc

#print axioms Inc.skip
#print axioms Inc.missing
#print axioms Inc.copy_one
#print axioms Inc.unit_exact
#print axioms Inc.double
#print axioms Inc.setup
#print axioms Inc.slice
#print axioms Inc.deadline
#print axioms Inc.budget
#print axioms Inc.found
#print axioms Inc.unique
#print axioms Inc.start
#print axioms Inc.room
#print axioms Inc.advance_ok
#print axioms Inc.transfer_ok
#print axioms Inc.after_count
#print axioms Inc.outside
#print axioms Inc.prefix_write
#print axioms Inc.inside
#print axioms Inc.initial_valid
#print axioms Inc.bounds
#print axioms Inc.ready
#print axioms Inc.no_gap
#print axioms Inc.init_step
#print axioms Inc.mirror_test
#print axioms Inc.mirrored
#print axioms Inc.maintained
#print axioms Inc.finish
#print axioms Inc.complete
#print axioms Inc.first
#print axioms Inc.cutover
#print axioms Inc.put_refines
#print axioms Inc.private_exact
#print axioms Inc.rollback_exact
#print axioms Inc.reserve_once
#print axioms Inc.transfer_ownership
#print axioms Inc.teardown
#print axioms Inc.projects
#print axioms Inc.Machine.valid
#print axioms Inc.verified
#print axioms Inc.windows
#print axioms Inc.alloc_bounds
#print axioms Inc.address
#print axioms Inc.unique_address
#print axioms Inc.store_refines
#print axioms Inc.aligned
#print axioms Inc.attach_step
#print axioms Inc.overhead
#print axioms Inc.part_sum
#print axioms Inc.dispose_iff
#print axioms Inc.dispose_once
#print axioms Inc.releases_once
#print axioms Inc.cursor
#print axioms Inc.attach_refines
#print axioms Inc.failure_balanced
#print axioms Inc.denial
#print axioms Inc.requested_bound
#print axioms Inc.physical
#print axioms Inc.acquired
#print axioms Inc.charged
#print axioms Inc.total_charge
#print axioms Inc.pending_release
