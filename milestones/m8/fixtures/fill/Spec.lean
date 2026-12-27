namespace F_fill

def pre (a : Args) : Prop := a.p_n ≤ a.p_dst.size

def filled (a t : Args) (k : Nat) : Prop :=
  t.p_n = a.p_n ∧ t.p_x = a.p_x ∧ t.p_dst.size = a.p_dst.size ∧
  (∀ j, j < k → t.p_dst.data j = a.p_x) ∧
  (∀ j, k ≤ j → j < a.p_dst.size → t.p_dst.data j = a.p_dst.data j)

def post (a t : Args) (r : Nat) : Prop :=
  r = a.p_n ∧ filled a t a.p_n

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, 1, 42⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_fill
