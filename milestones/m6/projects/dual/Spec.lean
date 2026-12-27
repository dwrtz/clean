-- The left stack grows upward from zero and the right stack grows downward
-- from cap. A larger backing buffer is allowed. Its tail must remain intact.
def Well (s : Obj) : Prop :=
  s.f_cap ≤ s.f_data.size ∧ s.f_left + s.f_right ≤ s.f_cap

def Separated (s : Obj) : Prop :=
  (∀ i, i < s.f_left → i < s.f_data.size) ∧
  (∀ j, j < s.f_right → s.f_cap - j - 1 < s.f_data.size) ∧
  (∀ i j, i < s.f_left → j < s.f_right → i < s.f_cap - j - 1)

def Full (s : Obj) : Prop := s.f_left + s.f_right = s.f_cap
instance (s : Obj) : Decidable (Full s) := by unfold Full; infer_instance

-- An interior state with both stacks nonempty and one free slot.
def sample : Obj := ⟨⟨3, fun i => if i = 0 then 10 else 20⟩, 3, 1, 1⟩

namespace F_push_left

def pre (a : Args) : Prop := Well a.p_s

def pushed (a : Args) : Args :=
  {a with p_s := {a.p_s with
    f_data := a.p_s.f_data.put a.p_s.f_left a.p_x
    f_left := a.p_s.f_left + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if Full a.p_s then r = false ∧ t = a
  else r = true ∧ t = pushed a ∧ t.p_s.f_data.data a.p_s.f_left = a.p_x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 30⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_push_left

namespace F_push_right

def pre (a : Args) : Prop := Well a.p_s

def pushed (a : Args) : Args :=
  {a with p_s := {a.p_s with
    f_data := a.p_s.f_data.put (a.p_s.f_cap - a.p_s.f_right - 1) a.p_x
    f_right := a.p_s.f_right + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if Full a.p_s then r = false ∧ t = a
  else r = true ∧ t = pushed a ∧ t.p_s.f_data.data (t.p_s.f_cap - t.p_s.f_right) = a.p_x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 30⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_push_right

namespace F_pop_left

def pre (a : Args) : Prop := Well a.p_s ∧ 0 < a.p_out.size

def top (a : Args) : Nat := a.p_s.f_data.data (a.p_s.f_left - 1)

def popped (a : Args) : Args :=
  ⟨{a.p_s with f_left := a.p_s.f_left - 1}, a.p_out.put 0 (top a)⟩

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if a.p_s.f_left = 0 then r = false ∧ t = a
  else r = true ∧ t = popped a ∧ t.p_out.data 0 = top a

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_pop_left

namespace F_pop_right

def pre (a : Args) : Prop := Well a.p_s ∧ 0 < a.p_out.size

def top (a : Args) : Nat := a.p_s.f_data.data (a.p_s.f_cap - a.p_s.f_right)

def popped (a : Args) : Args :=
  ⟨{a.p_s with f_right := a.p_s.f_right - 1}, a.p_out.put 0 (top a)⟩

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if a.p_s.f_right = 0 then r = false ∧ t = a
  else r = true ∧ t = popped a ∧ t.p_out.data 0 = top a

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_pop_right
