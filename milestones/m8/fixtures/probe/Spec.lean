def invariant (_ : Obj) : Prop := True
theorem initial : invariant Obj.empty := trivial

namespace F_replace
def post (a t : Args) (permit r : Bool) : Prop :=
  r = permit ∧ if permit then
    t.p_s.f_mem.buf.size = 1 ∧ t.p_s.f_mem.buf.data 0 = a.p_x ∧
    t.p_s.f_mem.issued = a.p_s.f_mem.issued + 1
  else t = a
end F_replace

namespace F_drop
def post (_ : Args) (t : Args) (_ : Bool) (r : Bool) : Prop :=
  r = true ∧ t.p_s.f_mem.buf.size = 0
end F_drop
