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
