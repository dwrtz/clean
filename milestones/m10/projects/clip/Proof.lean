namespace F_clip_chunk

theorem hits_le (src : Nat → Nat) (c n : Nat) : hits src c n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [hits]
    split <;> omega

theorem hits_mono (src : Nat → Nat) (c : Nat) {i j : Nat} (h : i ≤ j) :
    hits src c i ≤ hits src c j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp only [this,Nat.le_refl]
  | succ j ih =>
    by_cases eq : i = j+1
    · simp only [eq,Nat.le_refl]
    have earlier := ih (by omega)
    rw [hits]
    omega

theorem hits_shift (src : Nat → Nat) (c base len : Nat) :
    hits (fun i => src (base+i)) c len = hits src c (base+len) - hits src c base := by
  induction len with
  | zero => simp [hits]
  | succ n ih =>
    have mono := hits_mono src c (Nat.le_add_right base n)
    rw [hits, Nat.add_succ, hits, ih]
    omega

-- A worker iteration touches just the current index and its private counters.
def advance (s : State) : State :=
  ⟨{s.a with p_dst := s.a.p_dst.put s.v_i (min (s.a.p_src.data s.v_i) s.a.p_ceiling)},
    s.v_i + 1, s.v_count + (if s.a.p_src.data s.v_i > s.a.p_ceiling then 1 else 0)⟩

theorem step_exact (s : State) (fuel : Nat) (size : pre s.a) (bound : s.a.p_n ≤ maxWord)
    (active : s.v_i < s.a.p_n) (cnt : s.v_count ≤ s.v_i) :
    step1 fuel s = some (advance s,none) := by
  have inc : s.v_i + 1 ≤ maxWord := by omega
  have add : s.v_count + 1 ≤ maxWord := by omega
  by_cases over : s.a.p_src.data s.v_i > s.a.p_ceiling
  · simp [step1, CL.seq, CL.branch, CL.gt, CL.load, CL.get, CL.store, CL.assign, CL.add, CL.lit,
      size.1, size.2, active, inc, add, over, advance, Nat.min_eq_right (Nat.le_of_lt over)]
  · simp [step1, CL.seq, CL.branch, CL.gt, CL.load, CL.get, CL.store, CL.assign, CL.add, CL.lit,
      size.1, size.2, active, inc, over, advance, Nat.min_eq_left (Nat.le_of_not_gt over)]

def inv (a : Args) (s : State) : Prop :=
  s.a.p_src = a.p_src ∧ s.a.p_n = a.p_n ∧ s.a.p_ceiling = a.p_ceiling ∧
  s.a.p_dst.size = a.p_n ∧ s.v_i ≤ a.p_n ∧ s.v_count = hits a.p_src.data a.p_ceiling s.v_i ∧
  (∀ j, j < s.v_i → s.a.p_dst.data j = min (a.p_src.data j) a.p_ceiling) ∧
  (∀ j, s.v_i ≤ j → s.a.p_dst.data j = a.p_dst.data j)

theorem advance_inv {a : Args} {s : State} (ok : inv a s) (active : s.v_i < a.p_n) :
    inv a (advance s) := by
  obtain ⟨src,n,c,sz,_,num,done,rest⟩ := ok
  refine ⟨src,n,c,sz,active,?_,?_,?_⟩
  · simp [advance,src,c,num,hits]
  · intro j hj
    change j < s.v_i+1 at hj
    by_cases eq : j = s.v_i
    · simp [advance,eq,src,c]
    · simp [advance,eq,done j (by omega)]
  · intro j hj
    change s.v_i+1 ≤ j at hj
    simp [advance,show j ≠ s.v_i by omega,rest j (by omega)]

-- For this worker a single unit of fuel corresponds to one loop guard.
-- Every adequate budget has the same final state and reduction value.
theorem exact_run (a : Args) (legal : valid a) (size : pre a) :
    ∃ t r, post a t.a r ∧ ∀ f, body f (init a) =
      if a.p_n < f then some (t,some r) else none := by
  have runs (n : Nat) (s : State) (ok : inv a s) (rem : a.p_n - s.v_i = n) :
      ∃ t, inv a t ∧ t.v_i = a.p_n ∧
        ∀ f, CL.loop cond1 step1 f s = if n < f then some (t,none) else none := by
    induction n generalizing s with
    | zero =>
      have bound := ok.2.2.2.2.1
      have eq : s.v_i = a.p_n := by omega
      refine ⟨s, ok, eq, ?_⟩
      rintro (_|f)
      · rfl
      · simp [CL.loop,cond1,CL.lt,CL.get,eq,ok.2.1]
    | succ n ih =>
      have hi : s.v_i < a.p_n := by omega
      have active : s.v_i < s.a.p_n := by rw [ok.2.1]; exact hi
      have bound : s.a.p_n ≤ maxWord := by rw [ok.2.1]; exact legal.2.2.1
      have same : pre s.a := by simp [pre,ok.1,ok.2.1,size.1,ok.2.2.2.1]
      have cnt : s.v_count ≤ s.v_i := by rw [ok.2.2.2.2.2.1]; exact hits_le _ _ _
      obtain ⟨t,invT,done,next⟩ :=
        ih (advance s) (advance_inv ok hi) (by change a.p_n - (s.v_i+1) = n; omega)
      refine ⟨t,invT,done,?_⟩
      rintro (_|f)
      · rfl
      · rw [CL.loop]
        simp [cond1,CL.lt,CL.get,active,step_exact s f same bound active cnt]
        exact next f
  obtain ⟨t,ok,done,run⟩ := runs a.p_n (init a) (by simp [init,inv,hits,size.2]) rfl
  obtain ⟨src,_,_,sz,_,num,written,_⟩ := ok
  rw [done] at num written
  refine ⟨t,t.v_count,⟨num,src,sz,written⟩,?_⟩
  intro f
  unfold body
  rw [CL.seq_continue (t := init a),CL.seq_continue (t := init a)]
  · by_cases h : a.p_n < f
    · rw [if_pos h]
      exact CL.seq_continue (by rw [run,if_pos h])
    · rw [if_neg h]
      exact CL.seq_fail (by rw [run,if_neg h])
  · rfl
  · rfl

theorem all_fuel (a : Args) (hv : valid a) (hp : pre a) (f : Nat) :
    (if a.p_n < f then ∃ t r, body f (init a) = some (t,some r) ∧ post a t.a r
     else body f (init a) = none) := by
  obtain ⟨t,r,ok,run⟩ := exact_run a hv hp
  split
  next enough => exact ⟨t,r,by rw [run,if_pos enough],ok⟩
  next short => rw [run,if_neg short]

theorem proved : Claim := by
  intro a hv hp
  have enough := all_fuel a hv hp (a.p_n+1)
  rw [if_pos (Nat.lt_succ_self _)] at enough
  exact ⟨a.p_n+1,enough⟩

end F_clip_chunk
