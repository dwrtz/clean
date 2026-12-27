theorem separated_of_well {s : Obj} (h : Well s) : Separated s := by
  unfold Well at h
  unfold Separated
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

namespace F_push_left

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, x⟩ := legal
  have ⟨physical, space⟩ := shape
  have sum : a.p_s.f_left + a.p_s.f_right ≤ maxWord := by omega
  by_cases full : Full a.p_s
  · refine ⟨0, init a, false, ?_, ?_⟩
    · unfold Full at full
      simp [body, init, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret, cap, full]
    · exact ⟨⟨data, cap, left, right, x⟩, shape, separated_of_well shape, by simp [full, init]⟩
  have gap : a.p_s.f_left + a.p_s.f_right ≠ a.p_s.f_cap := full
  have next : a.p_s.f_left + 1 ≤ maxWord := by omega
  have slot : a.p_s.f_left < a.p_s.f_data.size := by omega
  have kept : pre (pushed a) := by
    simp only [pre, Well, pushed, CL.Buf.put_size]
    omega
  refine ⟨0, init (pushed a), true, ?_, ?_⟩
  · simp [body, init, pushed, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret,
          CL.skip, CL.store, CL.assign, sum, gap, slot, next]
  · refine ⟨⟨CL.Buf.ok_put data _ x, cap, next, right, x⟩, kept, separated_of_well kept, ?_⟩
    simp [init, full, pushed]

end F_push_left

namespace F_push_right

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, x⟩ := legal
  have ⟨physical, space⟩ := shape
  have sum : a.p_s.f_left + a.p_s.f_right ≤ maxWord := by omega
  by_cases full : Full a.p_s
  · refine ⟨0, init a, false, ?_, ?_⟩
    · unfold Full at full
      simp [body, init, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret, cap, full]
    · exact ⟨⟨data, cap, left, right, x⟩, shape, separated_of_well shape, by simp [full, init]⟩
  have gap : a.p_s.f_left + a.p_s.f_right ≠ a.p_s.f_cap := full
  have next : a.p_s.f_right + 1 ≤ maxWord := by omega
  have sub1 : a.p_s.f_right ≤ a.p_s.f_cap := by omega
  have sub2 : 1 ≤ a.p_s.f_cap - a.p_s.f_right := by omega
  have slot : (a.p_s.f_cap - a.p_s.f_right - 1) < a.p_s.f_data.size := by omega
  have kept : pre (pushed a) := by
    simp only [pre, Well, pushed, CL.Buf.put_size]
    omega
  refine ⟨0, init (pushed a), true, ?_, ?_⟩
  · simp [body, init, pushed, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret,
          CL.skip, CL.store, CL.assign, sum, gap, slot, next, CL.sub, sub1, sub2]
  · refine ⟨⟨CL.Buf.ok_put data _ x, cap, left, next, x⟩, kept, separated_of_well kept, ?_⟩
    simp [init, full, pushed, Nat.sub_sub]

end F_push_right

namespace F_pop_left

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, out⟩ := legal
  have ⟨⟨physical, space⟩, writable⟩ := shape
  by_cases empty : a.p_s.f_left = 0
  · refine ⟨0, init a, false, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · exact ⟨⟨data, cap, left, right, out⟩, shape, separated_of_well shape.1, by simp [empty, init]⟩
  have positive : 1 ≤ a.p_s.f_left := by omega
  have next : a.p_s.f_left - 1 ≤ maxWord := by omega
  have slot : a.p_s.f_left - 1 < a.p_s.f_data.size := by omega
  have value : top a ≤ maxWord := data.2 _ slot
  have kept : pre (popped a) := by
    simp only [pre, Well, popped, CL.Buf.put_size]
    omega
  refine ⟨0, init (popped a), true, ?_, ?_⟩
  · simp [body, init, popped, top, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.load, CL.store, CL.assign, CL.sub, empty, slot, positive, writable]
  · refine ⟨⟨data, cap, next, right, CL.Buf.ok_put out 0 value⟩, kept, separated_of_well kept.1, ?_⟩
    simp [init, empty, popped]

end F_pop_left

namespace F_pop_right

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, out⟩ := legal
  have ⟨⟨physical, space⟩, writable⟩ := shape
  by_cases empty : a.p_s.f_right = 0
  · refine ⟨0, init a, false, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · exact ⟨⟨data, cap, left, right, out⟩, shape, separated_of_well shape.1, by simp [empty, init]⟩
  have positive : 1 ≤ a.p_s.f_right := by omega
  have next : a.p_s.f_right - 1 ≤ maxWord := by omega
  have sub : a.p_s.f_right ≤ a.p_s.f_cap := by omega
  have slot : a.p_s.f_cap - a.p_s.f_right < a.p_s.f_data.size := by omega
  have value : top a ≤ maxWord := data.2 _ slot
  have kept : pre (popped a) := by
    simp only [pre, Well, popped, CL.Buf.put_size]
    omega
  refine ⟨0, init (popped a), true, ?_, ?_⟩
  · simp [body, init, popped, top, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.load, CL.store, CL.assign, CL.sub, empty, slot, positive, writable, sub]
  · refine ⟨⟨data, cap, left, next, CL.Buf.ok_put out 0 value⟩, kept, separated_of_well kept.1, ?_⟩
    simp [init, empty, popped]

end F_pop_right
