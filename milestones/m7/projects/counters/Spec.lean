-- Every allocated word is a counter. Absent indices have count zero.
def invariant (c : Obj) : Prop := c.f_width = c.f_bins.buf.size
theorem initial : invariant Obj.empty := rfl

def count (c : Obj) (j : Nat) : Nat :=
  if j < c.f_width then c.f_bins.buf.data j else 0

namespace F_bump

def incremented (a t : Args) : Prop :=
  t.p_i = a.p_i ∧
  ∀ j, count t.p_c j = count a.p_c j + (if j = a.p_i then 1 else 0)

-- Existing indices never allocate. Growth uses exactly one new generation,
-- retires the old generation if present, and leaves intervening counts zero.
def post (a t : Args) (permit r : Bool) : Prop :=
  if a.p_i < a.p_c.f_width then
    if count a.p_c a.p_i = maxWord then r = false ∧ t = a
    else r = true ∧ t.p_c.f_width = a.p_c.f_width ∧
      t.p_c.f_bins.issued = a.p_c.f_bins.issued ∧
      t.p_c.f_bins.released = a.p_c.f_bins.released ∧ incremented a t
  else if a.p_i ≥ maxWord / 8 then r = false ∧ t = a
  else if permit then r = true ∧ t.p_c.f_width = a.p_i + 1 ∧
    t.p_c.f_bins.issued = a.p_c.f_bins.issued + 1 ∧
    t.p_c.f_bins.released = a.p_c.f_bins.issued ∧ incremented a t
  else r = false ∧ t = a

end F_bump

namespace F_lookup

def post (a t : Args) (_ : Bool) (r : Nat) : Prop := t = a ∧ r = count a.p_c a.p_i

end F_lookup

namespace F_destroy

def post (a t : Args) (_ : Bool) (r : Bool) : Prop :=
  r = true ∧ t.p_c.f_width = 0 ∧ t.p_c.f_bins.issued = a.p_c.f_bins.issued ∧
    (∀ j, count t.p_c j = 0)

end F_destroy
