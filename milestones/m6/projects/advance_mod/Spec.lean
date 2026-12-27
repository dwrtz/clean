namespace F_advance
def pre (a : Args) : Prop := a.p_pos < a.p_cap

def post (a t : Args) (r : Nat) : Prop :=
  t = a ∧ r < a.p_cap ∧ r = (a.p_pos + 1) % a.p_cap

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  exact ⟨⟨2, 3⟩, by simp [valid, pre, maxWord]⟩
end F_advance
