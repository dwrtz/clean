namespace F_advance
theorem proved : Claim := by
  intro a hv hp
  unfold pre at hp
  have fits : a.p_pos + 1 ≤ maxWord := Nat.le_trans hp hv.2
  apply CL.total0
  by_cases wraps : a.p_pos + 1 = a.p_cap
  · have pos : 0 < a.p_cap := by omega
    simp [body, init, CL.seq, CL.branch, CL.assign, CL.eq, CL.get, CL.ret, CL.lit,
          CL.add, CL.skip, CL.Meets, post, fits, wraps, hv.2, pos]
  · have small : a.p_pos + 1 < a.p_cap := by omega
    simp [body, init, CL.seq, CL.branch, CL.assign, CL.eq, CL.get, CL.ret, CL.lit,
          CL.add, CL.skip, CL.Meets, post, fits, wraps, small, Nat.mod_eq_of_lt small]
end F_advance
