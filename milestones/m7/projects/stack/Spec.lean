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
