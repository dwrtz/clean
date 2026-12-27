namespace F_fill

def inv (a : Args) (s : State) : Prop :=
  s.v_i ≤ a.p_n ∧ filled a s.a s.v_i

theorem proved : Claim := by
  intro a legal room
  have count : a.p_n ≤ maxWord := legal.2.1
  unfold pre at room
  unfold body
  apply CL.total_seq (t := init a)
  · intro fuel
    rfl
  apply CL.total_loop _ _ _ (inv a) (fun s => a.p_n - s.v_i)
  · intro s _
    simp [cond1, CL.lt, CL.get]
  · intro s state active fuel _
    obtain ⟨_, sameN, sameX, sameSize, before, after⟩ := state
    simp [cond1, CL.lt, CL.get, sameN] at active
    have inside : s.v_i < s.a.p_dst.size := by omega
    have fits : s.v_i + 1 ≤ maxWord := by omega
    let t : State := ⟨{s.a with p_dst := s.a.p_dst.put s.v_i s.a.p_x}, s.v_i + 1⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · simp [step1, CL.seq, CL.store, CL.assign, CL.get, CL.add, CL.lit, inside, fits, t]
    · refine ⟨active, sameN, sameX, sameSize, ?_, ?_⟩
      · intro j hj
        change j < s.v_i + 1 at hj
        change (s.a.p_dst.put s.v_i s.a.p_x).data j = a.p_x
        by_cases atCursor : j = s.v_i
        · simp [atCursor, sameX]
        · rw [CL.Buf.put_other _ _ _ _ atCursor]
          exact before j (by omega)
      · intro j hj inBounds
        change s.v_i + 1 ≤ j at hj
        change (s.a.p_dst.put s.v_i s.a.p_x).data j = a.p_dst.data j
        rw [CL.Buf.put_other _ _ _ _ (by omega)]
        exact after j (by omega) inBounds
    · change a.p_n - (s.v_i + 1) < a.p_n - s.v_i
      omega
  · intro s state done fuel
    obtain ⟨bound, facts⟩ := state
    simp [cond1, CL.lt, CL.get, facts.1] at done
    have eqn : s.v_i = a.p_n := by omega
    rw [eqn] at facts
    exact ⟨s, s.v_i, rfl, eqn, facts⟩
  · simp [inv, init, filled]

end F_fill
