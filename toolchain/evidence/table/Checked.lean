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
