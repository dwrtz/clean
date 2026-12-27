namespace F_lower_bound

def scanInv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_i ≤ a.p_n ∧ ∀ j, j < s.v_i → a.p_keys.data j < a.p_x

-- Short-circuit evaluation matters when i = n and n is the buffer length.
theorem guard (a : Args) (h : pre a) (s : State) (hs : scanInv a s) :
    cond1 s = some (decide (s.v_i < a.p_n ∧ a.p_keys.data s.v_i < a.p_x)) := by
  by_cases active : s.v_i < a.p_n
  · have inside := Nat.lt_of_lt_of_le active h.1
    simp [cond1, CL.both, CL.lt, CL.get, CL.load, hs.1, active, inside]
  · simp [cond1, CL.both, CL.lt, CL.get, hs.1, active]


-- Only the half-open interval [lo, hi) remains undecided.
def searchInv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_lo ≤ s.v_hi ∧ s.v_hi ≤ a.p_n ∧
  (∀ i, i < s.v_lo → a.p_keys.data i < a.p_x) ∧
  (∀ i, s.v_hi ≤ i → i < a.p_n → a.p_x ≤ a.p_keys.data i)

-- Both paths implement the same contract for every admissible input.
-- The threshold can affect performance without changing that contract.
private theorem dispatch {s : State} {c : CL.Expr State Bool}
    {left right : CL.Cmd State Nat} {result : State → Nat → Prop}
    (test : ∃ b, c s = some b)
    (scan : CL.Total left s result)
    (search : CL.Total right s result) :
    CL.Total (CL.seq (CL.branch c left CL.skip) right) s result := by
  obtain ⟨choice, h⟩ := test
  cases choice with
  | false =>
    apply CL.total_seq (t := s)
    · intro f
      simp [CL.branch, CL.skip, h]
    · exact search
  | true =>
    obtain ⟨f, t, x, run, ok⟩ := scan
    refine ⟨f, t, x, CL.seq_return ?_, ok⟩
    simp [CL.branch, h, run]

theorem proved : Claim := by
  intro a legal spec
  unfold body
  apply dispatch
  · simp [CL.le, CL.get, CL.lit]
  · have bound := legal.2.1
    apply CL.total_seq (t := init a)
    · intro f
      rfl
    apply CL.total_loop _ _ _ (scanInv a) (fun s => a.p_n - s.v_i)
    · intro s hs
      exact ⟨_, guard a spec s hs⟩
    · intro s hs test f _
      simp [guard a spec s hs] at test
      have safe : s.v_i + 1 ≤ maxWord := Nat.le_trans test.1 bound
      refine ⟨{s with v_i := s.v_i + 1}, ?_, ⟨hs.1, test.1, ?_⟩, ?_⟩
      · simp [step1, CL.assign, CL.add, CL.get, CL.lit, safe]
      · intro j hj
        change j < s.v_i + 1 at hj
        by_cases eq : j = s.v_i
        · exact eq.symm ▸ test.2
        · exact hs.2.2 _ (by omega)
      · change a.p_n - (s.v_i + 1) < a.p_n - s.v_i
        omega
    · intro s hs done f
      simp [guard a spec s hs] at done
      refine ⟨s, s.v_i, rfl, hs.1, hs.2.1, hs.2.2, ?_⟩
      intro j hj hjn
      have inside := Nat.lt_of_le_of_lt hj hjn
      exact Nat.le_trans (done inside) (spec.2 _ _ hj hjn)
    · simp [scanInv, init]
  · obtain ⟨size, sorted⟩ := spec
    have count := legal.2.1
    apply CL.total_seq (t := init a)
    · intro f
      rfl
    apply CL.total_seq (t := ⟨a, 0, 0, a.p_n, 0⟩)
    · intro f
      rfl
    apply CL.total_loop _ _ _ (searchInv a) (fun s => s.v_hi - s.v_lo)
    · intro s _
      simp [cond2, CL.lt, CL.get]
    · intro s state active fuel _
      obtain ⟨same, order, upper, before, after⟩ := state
      simp [cond2, CL.lt, CL.get] at active
      let m := s.v_lo + (s.v_hi - s.v_lo) / 2
      have mid : s.v_lo + (s.v_hi - s.v_lo) / 2 = m := rfl
      have low : s.v_lo ≤ m := by omega
      have high : m < s.v_hi := by omega
      have inside : m < a.p_keys.size := by omega
      have fits : m ≤ maxWord := by omega
      have nextFits : m + 1 ≤ maxWord := by omega
      by_cases below : a.p_keys.data m < a.p_x
      · refine ⟨⟨a, s.v_i, m+1, s.v_hi, m⟩, ?_, ⟨rfl, high, upper, ?_, after⟩, ?_⟩
        · simp [step2, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
            CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below, nextFits]
        · intro i hi
          change i < m + 1 at hi
          exact Nat.lt_of_le_of_lt (sorted i m (by omega) (by omega)) below
        · change s.v_hi - (m + 1) < s.v_hi - s.v_lo
          omega
      · refine ⟨⟨a, s.v_i, s.v_lo, m, m⟩, ?_, ⟨rfl, low, Nat.le_trans (Nat.le_of_lt high) upper, before, ?_⟩, ?_⟩
        · simp [step2, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
            CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below]
        · intro i hi hn
          exact Nat.le_trans (Nat.le_of_not_gt below) (sorted m i hi hn)
        · change m - s.v_lo < s.v_hi - s.v_lo
          omega
    · intro s state done fuel
      obtain ⟨same, order, upper, before, after⟩ := state
      simp [cond2, CL.lt, CL.get] at done
      have closed : s.v_lo = s.v_hi := by omega
      rw [← closed] at upper after
      exact ⟨s, s.v_lo, rfl, same, upper, before, after⟩
    · simp [searchInv]
      intros
      omega

end F_lower_bound
