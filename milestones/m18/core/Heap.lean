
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
