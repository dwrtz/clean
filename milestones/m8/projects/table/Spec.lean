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
