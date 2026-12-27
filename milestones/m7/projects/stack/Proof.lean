namespace F_push

theorem appended (s t : Obj) (x : Nat) (len : t.f_len = s.f_len + 1)
    (old : ∀ i, i < s.f_len → t.f_data.buf.data i = s.f_data.buf.data i)
    (top : t.f_data.buf.data s.f_len = x) :
    contents t = contents s ++ [x] := by
  unfold contents
  rw [len, List.range_succ, List.map_append, List.map_singleton, top]
  exact congrArg (fun xs => xs ++ [x]) (List.map_congr_left fun i hi =>
    old i (List.mem_range.mp hi))

theorem kept_inPlace (a : Args) :
    contents (inPlace a).p_s = contents a.p_s ++ [a.p_x] := by
  apply appended _ _ _ rfl
  · intro i hi
    exact Buf.put_other _ _ _ _ (Nat.ne_of_lt hi)
  · exact Buf.put_same _ _ _

theorem kept_grown (a : Args) :
    contents (grown a).p_s = contents a.p_s ++ [a.p_x] := by
  apply appended _ _ _ rfl
  · intro i hi
    simp [grown, Nat.ne_of_lt hi, hi]
  · exact Buf.put_same _ _ _

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  have hx : a.p_x ≤ maxWord := hv.2
  have cap : a.p_s.f_cap ≤ maxWord := hv.1.1.2.2
  have ⟨len, size⟩ := hv.1.2
  by_cases full : a.p_s.f_len = a.p_s.f_cap
  case neg =>
    have slot : a.p_s.f_len < a.p_s.f_data.buf.size := by omega
    have inc : a.p_s.f_len + 1 ≤ maxWord := by omega
    refine ⟨0, init (inPlace a) permit, true, ?_, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.skip, CL.assign, CL.add,
            CL.lit, CL.ret, Heap.store, inPlace, full, h.1.1, slot, inc]
    · exact ⟨⟨⟨h.1, Buf.ok_put h.2 _ hx⟩, inc, cap⟩, by
        simp only [init, inPlace, invariant, Buf.put_size]
        omega⟩
    · rw [post, if_neg full]
      exact ⟨rfl, rfl, kept_inPlace a⟩
  by_cases huge : a.p_s.f_cap > 1152921504606846975
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.get, CL.lit, CL.ret, full, huge]
    · rw [post, if_pos full, if_pos (Or.inl huge)]
      exact ⟨rfl, rfl⟩
  have dbl : a.p_s.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have larger : a.p_s.f_cap < growth a.p_s.f_cap := by unfold growth; split <;> omega
  have bytes : growth a.p_s.f_cap ≤ maxWord / 8 := by
    unfold growth maxWord
    split <;> omega
  have positive : 0 < growth a.p_s.f_cap := by omega
  have max : growth a.p_s.f_cap ≤ maxWord := by omega
  have inc : a.p_s.f_cap + 1 ≤ maxWord := by omega
  cases permit with
  | false =>
    have same : (⟨⟨a.p_s.f_data, a.p_s.f_len, a.p_s.f_cap⟩, a.p_x⟩ : Args) = a := rfl
    refine ⟨0, ⟨a, false, growth a.p_s.f_cap, false⟩, false, ?_, hv.1, ?_⟩
    · by_cases z : a.p_s.f_cap = 0
      · simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, Heap.alloc, growth, full, z, h.1.2.1, maxWord]
        simpa only [full, z] using same
      · simp [growth, z] at bytes positive
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.mul, Heap.alloc, growth, full, huge, z, h.1.2.1, dbl, bytes, positive]
        simpa only [full] using same
    · rw [post, if_pos full, if_pos (Or.inr rfl)]
      exact ⟨rfl, rfl⟩
  | true =>
    refine ⟨0, ⟨grown a, true, growth a.p_s.f_cap, true⟩, true, ?_, ?_, ?_⟩
    · by_cases z : a.p_s.f_cap = 0
      · have null : a.p_s.f_data.buf.size = 0 := by omega
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.add, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
             grown, growth, full, z, h.1.1, h.1.2.1, null, h.1.empty null, maxWord]
      · have live : a.p_s.f_data.buf.size ≠ 0 := by omega
        have room := Nat.le_of_lt larger
        simp [growth, z] at bytes positive larger room
        simp [body, init, CL.seq, CL.branch, CL.eq, CL.gt, CL.ne, CL.get, CL.lit, CL.ret,
             CL.assign, CL.skip, CL.mul, CL.add, Heap.alloc, Heap.copy, Heap.free, Heap.install,
             Heap.store, grown, growth, full, z, huge, h.1.1, h.1.2.1, size, dbl, bytes, positive,
             larger, room, inc, h.1.live live]
    · have copied := Buf.copyPrefix_ok (Buf.zero_ok bytes) h.2
        (show a.p_s.f_len ≤ a.p_s.f_data.buf.size by omega)
      exact ⟨⟨Heap.installed_ok _ (Buf.ok_put copied _ hx) positive, by
        change a.p_s.f_len + 1 ≤ maxWord; omega, max⟩, by
          exact ⟨by change a.p_s.f_len + 1 ≤ growth a.p_s.f_cap; omega, rfl⟩⟩
    · rw [post, if_pos full, if_neg (by simp [huge])]
      exact ⟨rfl, rfl, kept_grown a⟩

end F_push

namespace F_pop

theorem removed (a : Args) (pos : 0 < a.p_s.f_len) :
    contents a.p_s = contents (popped a).p_s ++ [(popped a).p_out.data 0] := by
  simp only [popped, contents, Buf.put_same]
  have last := List.range_succ (n := a.p_s.f_len - 1)
  rw [show (a.p_s.f_len - 1).succ = a.p_s.f_len by omega] at last
  rw [last, List.map_append, List.map_singleton]

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  have ⟨len, size⟩ := hv.1.2
  by_cases empty : a.p_s.f_len = 0
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · simp [post, init, empty]
  have pos : 1 ≤ a.p_s.f_len := by omega
  have slot : a.p_s.f_len - 1 < a.p_s.f_data.buf.size := by omega
  have cap := hv.1.1.2.2
  refine ⟨0, init (popped a) permit, true, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.assign, CL.sub, CL.store, Heap.load, empty, pos, slot, h.1.1, hv.2.2, popped]
  · exact ⟨⟨h, by change a.p_s.f_len - 1 ≤ maxWord; omega, cap⟩,
      by change a.p_s.f_len - 1 ≤ a.p_s.f_cap; omega, size⟩
  · rw [post, if_neg empty]
    exact ⟨rfl, rfl, removed a pos⟩

end F_pop

namespace F_destroy

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_data.ok := hv.1.1.1
  refine ⟨0, init (drained a) permit, true, ?_, ?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  · by_cases z : a.p_s.f_data.buf.size = 0
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.assign, Heap.free, Heap.clear,
            h.1.1, h.1.2.1, z, drained, h.1.empty z]
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.assign, Heap.free, Heap.clear,
            h.1.1, h.1.2.1, z, drained, h.1.live z]
  · exact ⟨⟨Heap.empty_ok _, Nat.zero_le _, Nat.zero_le _⟩, Nat.le_refl _, rfl⟩

end F_destroy
