-- Overwriting a slot beyond the counted prefix cannot change the count.
theorem outside (b : Buf) (i y x n : Nat) (after : n ≤ i) :
    tally (b.put i y) x n = tally b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih (by omega), Buf.put_other _ _ _ _ (by omega)]

-- In a counted prefix a write exchanges one occurrence, even if the old
-- and new values coincide.
theorem replace_count (b : Buf) (i y x n : Nat) (inside : i < n) :
    tally (b.put i y) x n + hit (b.data i) x = tally b x n + hit y x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tally, tally]
    by_cases h : i = n
    · subst i
      rw [outside _ _ _ _ _ (by omega), Buf.put_same]
      omega
    · rw [Buf.put_other _ _ _ _ (by omega)]
      have := ih (by omega)
      omega

theorem erase_count (b : Buf) (i x n : Nat) (inside : i < n) :
    tally (b.put i (b.data (n-1))) x (n-1) + hit (b.data i) x = tally b x n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one, tally]
    by_cases h : i = n
    · subst i
      rw [outside _ _ _ _ _ (by omega)]
    · exact replace_count _ _ _ _ _ (by omega)

namespace F_bag_insert

theorem proved : Claim := by
  intro a legal room
  by_cases full : a.p_b.f_len ≥ a.p_b.f_cap
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, full]
    · simp [full, init]
  have size := room.2
  have cap := legal.2.1
  have index : a.p_b.f_len < a.p_b.f_data.size := by omega
  have fitsWord : a.p_b.f_len + 1 ≤ maxWord := by omega
  refine ⟨0, ⟨inserted a⟩, true, ?_, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.assign,
      CL.ret, CL.lit, CL.add, full, index, fitsWord, inserted]
  · exact ⟨Buf.ok_put legal.1 _ legal.2.2.2, cap, fitsWord, legal.2.2.2⟩
  · exact ⟨Nat.lt_of_not_ge full, size⟩
  · rw [if_neg full]
    refine ⟨rfl, rfl, fun x => ?_⟩
    simp [count, inserted, tally, outside, Buf.put_same]

end F_bag_insert

namespace F_bag_erase

theorem proved : Claim := by
  intro a legal room
  by_cases past : a.p_i ≥ a.p_b.f_len
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, past]
    · simp [past, init]
  have size := room.2
  have bounds := room.1
  have len := legal.2.2.1
  have pos : 1 ≤ a.p_b.f_len := by omega
  have src : a.p_b.f_len - 1 < a.p_b.f_data.size := by omega
  have dst : a.p_i < a.p_b.f_data.size := by omega
  refine ⟨0, ⟨erased a⟩, true, ?_, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.assign,
      CL.ret, CL.lit, CL.sub, CL.load, past, src, dst, pos, erased]
  · exact ⟨Buf.ok_put legal.1 _ (legal.1.2 _ src), legal.2.1,
      Nat.le_trans (Nat.sub_le _ _) len, legal.2.2.2⟩
  · exact ⟨Nat.le_trans (Nat.sub_le _ _) bounds, size⟩
  · rw [if_neg past]
    exact ⟨rfl, rfl, fun x => erase_count _ _ x _ (Nat.lt_of_not_ge past)⟩

end F_bag_erase

namespace F_bag_clear

theorem proved : Claim := by
  intro a legal room
  refine ⟨0, ⟨⟨{a.p_b with f_len := 0}⟩⟩, true, rfl, ?_, ?_, rfl, rfl, fun _ => rfl⟩
  · exact ⟨legal.1, legal.2.1, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, room.2⟩

end F_bag_clear

namespace F_bag_peek

theorem proved : Claim := by
  intro a legal room
  by_cases past : a.p_i ≥ a.p_b.f_len
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, past]
    · simp [past, init]
  have size := room.1.2
  have bounds := room.1.1
  have dst := room.2
  have src : a.p_i < a.p_b.f_data.size := by omega
  refine ⟨0, ⟨{a with p_out := a.p_out.put 0 (a.p_b.f_data.data a.p_i)}⟩, true, ?_,
    ?_, ⟨room.1, dst⟩, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.load,
      CL.ret, CL.lit, past, src, dst]
  · exact ⟨legal.1, legal.2.1, legal.2.2.1, legal.2.2.2.1,
      Buf.ok_put legal.2.2.2.2 0 (legal.1.2 _ src)⟩
  · simp [past]

end F_bag_peek
