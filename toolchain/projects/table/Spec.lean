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
