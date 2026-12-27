namespace F_lower_bound

def inv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_i ≤ a.p_n ∧ ∀ j, j < s.v_i → a.p_keys.data j < a.p_x

-- Short-circuit evaluation matters when i = n and n is the buffer length.
theorem guard (a : Args) (h : pre a) (s : State) (hs : inv a s) :
    cond1 s = some (decide (s.v_i < a.p_n ∧ a.p_keys.data s.v_i < a.p_x)) := by
  by_cases active : s.v_i < a.p_n
  · have inside := Nat.lt_of_lt_of_le active h.1
    simp [cond1, CL.both, CL.lt, CL.get, CL.load, hs.1, active, inside]
  · simp [cond1, CL.both, CL.lt, CL.get, hs.1, active]

theorem proved : Claim := by
  intro a hv hp
  have bound := hv.2.1
  unfold body
  apply CL.total_seq (t := init a)
  · intro f
    rfl
  apply CL.total_loop _ _ _ (inv a) (fun s => a.p_n - s.v_i)
  · intro s hs
    exact ⟨_, guard a hp s hs⟩
  · intro s hs test f _
    simp [guard a hp s hs] at test
    have safe : s.v_i + 1 ≤ maxWord := Nat.le_trans test.1 bound
    refine ⟨⟨s.a, s.v_i + 1⟩, ?_, ⟨hs.1, test.1, ?_⟩, ?_⟩
    · simp [step1, CL.assign, CL.add, CL.get, CL.lit, safe]
    · intro j hj
      change j < s.v_i + 1 at hj
      by_cases eq : j = s.v_i
      · exact eq.symm ▸ test.2
      · exact hs.2.2 _ (by omega)
    · change a.p_n - (s.v_i + 1) < a.p_n - s.v_i
      omega
  · intro s hs done f
    simp [guard a hp s hs] at done
    refine ⟨s, s.v_i, rfl, hs.1, hs.2.1, hs.2.2, ?_⟩
    intro j hj hjn
    have inside := Nat.lt_of_le_of_lt hj hjn
    exact Nat.le_trans (done inside) (hp.2 _ _ hj hjn)
  · simp [inv, init]

end F_lower_bound
