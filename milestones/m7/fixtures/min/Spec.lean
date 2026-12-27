namespace F_smaller
def pre (_ : Args) : Prop := True

def post (s t : Args) (r : Nat) : Prop :=
  t = s ∧ r ≤ s.p_a ∧ r ≤ s.p_b ∧ (r = s.p_a ∨ r = s.p_b)

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  exact ⟨⟨1, 3⟩, by simp [valid, maxWord], trivial⟩
end F_smaller
