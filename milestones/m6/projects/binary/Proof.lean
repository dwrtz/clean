namespace F_lower_bound

-- Only the half-open interval [lo, hi) remains undecided.
def inv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_lo ≤ s.v_hi ∧ s.v_hi ≤ a.p_n ∧
  (∀ i, i < s.v_lo → a.p_keys.data i < a.p_x) ∧
  (∀ i, s.v_hi ≤ i → i < a.p_n → a.p_x ≤ a.p_keys.data i)

theorem proved : Claim := by
  intro a legal spec
  obtain ⟨size, sorted⟩ := spec
  have count := legal.2.1
  unfold body
  apply CL.total_seq (t := init a)
  · intro f
    rfl
  apply CL.total_seq (t := ⟨a, 0, a.p_n, 0⟩)
  · intro f
    rfl
  apply CL.total_loop _ _ _ (inv a) (fun s => s.v_hi - s.v_lo)
  · intro s _
    simp [cond1, CL.lt, CL.get]
  · intro s state active fuel _
    obtain ⟨same, order, upper, before, after⟩ := state
    simp [cond1, CL.lt, CL.get] at active
    let m := s.v_lo + (s.v_hi - s.v_lo) / 2
    have mid : s.v_lo + (s.v_hi - s.v_lo) / 2 = m := rfl
    have low : s.v_lo ≤ m := by omega
    have high : m < s.v_hi := by omega
    have inside : m < a.p_keys.size := by omega
    have fits : m ≤ maxWord := by omega
    have nextFits : m + 1 ≤ maxWord := by omega
    by_cases below : a.p_keys.data m < a.p_x
    · refine ⟨⟨a, m+1, s.v_hi, m⟩, ?_, ⟨rfl, high, upper, ?_, after⟩, ?_⟩
      · simp [step1, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
          CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below, nextFits]
      · intro i hi
        change i < m + 1 at hi
        exact Nat.lt_of_le_of_lt (sorted i m (by omega) (by omega)) below
      · change s.v_hi - (m + 1) < s.v_hi - s.v_lo
        omega
    · refine ⟨⟨a, s.v_lo, m, m⟩, ?_, ⟨rfl, low, Nat.le_trans (Nat.le_of_lt high) upper, before, ?_⟩, ?_⟩
      · simp [step1, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
          CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below]
      · intro i hi hn
        exact Nat.le_trans (Nat.le_of_not_gt below) (sorted m i hi hn)
      · change m - s.v_lo < s.v_hi - s.v_lo
        omega
  · intro s state done fuel
    obtain ⟨same, order, upper, before, after⟩ := state
    simp [cond1, CL.lt, CL.get] at done
    have closed : s.v_lo = s.v_hi := by omega
    rw [← closed] at upper after
    exact ⟨s, s.v_lo, rfl, same, upper, before, after⟩
  · simp [inv]
    intros
    omega

end F_lower_bound
