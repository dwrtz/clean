namespace F_advance
theorem proved : Claim := by
  intro a hv hp
  unfold pre at hp
  have fits : a.p_pos + 1 ≤ maxWord := Nat.le_trans hp hv.2
  have pos : 0 < a.p_cap := by omega
  apply CL.total0
  simp [body, init, CL.ret, CL.umod, CL.add, CL.get, CL.lit, CL.Meets, post,
        fits, Nat.ne_of_gt pos, Nat.mod_lt _ pos]
end F_advance
