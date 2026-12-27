namespace F_lower_bound

def pre (a : Args) : Prop :=
  a.p_n ≤ a.p_keys.size ∧
  ∀ i j, i ≤ j → j < a.p_n → a.p_keys.data i ≤ a.p_keys.data j

def post (a t : Args) (r : Nat) : Prop :=
  t = a ∧ r ≤ a.p_n ∧
  (∀ i, i < r → a.p_keys.data i < a.p_x) ∧
  (∀ i, r ≤ i → i < a.p_n → a.p_x ≤ a.p_keys.data i)

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  exact ⟨⟨⟨4, fun _ => 7⟩, 4, 7⟩, by simp [valid, pre, maxWord, CL.Buf.ok]⟩

end F_lower_bound
