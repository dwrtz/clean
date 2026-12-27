
open CLean.Proc

def remaining (s : State) := (s.word "left").toNat

def admissible (s : State) := remaining s ≤ s.size "data"

def step (s : State) : State :=
  (s.set "left" (s.word "left" - 1)).write "data" (remaining s - 1) (s.word "value")

private theorem pred_exact (s : State) (h : 0 < remaining s) :
    (s.word "left" - 1).toNat = remaining s - 1 := by
  unfold remaining at *
  rw [UInt64.toNat_sub_of_le (s.word "left") 1 (UInt64.le_iff_toNat_le.mpr h)]
  rfl

/-- The write follows the decrement. Both use the old length. -/
theorem cl_one_spec : Total Translation.program cl_one
    (fun s => admissible s ∧ 0 < remaining s) (fun s t => t = step s) := by
  rintro s ⟨bound,pos⟩
  refine ⟨step s, ?_, rfl⟩
  have index := pred_exact s pos
  unfold admissible at bound
  unfold step
  rw [← index]
  exact .seq (.assign rfl) (.seq (.store rfl (by
    change (s.word "left" - 1).toNat < s.size "data"
    omega) rfl) .skip)

private def more : Guard := ⟨.ne,.field "left",.lit 0⟩

def FillInv (s t : State) : Prop :=
  remaining t ≤ remaining s ∧ t.size = s.size ∧
  (∀ x, x ≠ "left" → t.word x = s.word x) ∧
  (∀ x j, t.cell x j = if x = "data" ∧ remaining t ≤ j ∧ j < remaining s then
    s.word "value" else s.cell x j)

private theorem advance (s t : State) (h : FillInv s t) (pos : 0 < remaining t) :
    FillInv s (step t) ∧ remaining (step t) < remaining t := by
  have pred : remaining (step t) = remaining t - 1 := pred_exact t pos
  obtain ⟨le,size,words,cells⟩ := h
  refine ⟨⟨by omega, size, ?_, ?_⟩, by omega⟩
  · intro x ne
    simpa [step, State.set, State.write, ne] using words x ne
  · intro x j
    rw [pred]
    change (if x = "data" ∧ j = remaining t - 1 then t.word "value" else t.cell x j) = _
    rw [cells, words "value" (by decide)]
    grind

/-- Fill exactly the original prefix and preserve all unrelated state. -/
theorem cl_fill_spec : Total Translation.program cl_fill admissible
    (fun s t => FillInv s t ∧ remaining t = 0) := by
  intro s hs
  have tick := cl_one_spec.call (name := "cl_one") (by rfl)
  have body : Total Translation.program (.seq (.call "cl_one") .skip)
      (fun t => FillInv s t ∧ more.eval t = some true)
      (fun t u => FillInv s u ∧ remaining u < remaining t) := by
    rintro t ⟨h,guard⟩
    have pos : 0 < remaining t := by
      change some (t.word "left" != (0 : UInt64)) = some true at guard
      simp at guard
      have : (t.word "left").toNat ≠ 0 := fun he => guard (UInt64.toNat_inj.mp he)
      unfold remaining
      omega
    have ok : admissible t := by
      unfold admissible at *
      rw [h.2.1]
      exact Nat.le_trans h.1 hs
    obtain ⟨u,run,rfl⟩ := tick t ⟨ok,pos⟩
    exact ⟨_,.seq run .skip,advance s t h pos⟩
  have loop := Total.whileLoop (FillInv s) remaining (fun t _ => ⟨t.word "left" != 0,rfl⟩) body
  have start : FillInv s s := by simp [FillInv]; grind
  obtain ⟨t,run,h,last⟩ := loop s start
  refine ⟨t,.seq run .skip,h,?_⟩
  change some (t.word "left" != (0 : UInt64)) = some false at last
  simp at last
  simp [remaining,last]

/-- The empty branch never evaluates the potentially wrapping subscript. -/
theorem cl_sample_spec : Total Translation.program cl_sample admissible
    (fun s t => t = s.set "value" (if remaining s = 0 then 0
      else s.cell "data" (remaining s - 1))) := by
  intro s hs
  dsimp only
  by_cases h : remaining s = 0
  · rw [if_pos h]
    have eq : s.word "left" = 0 := UInt64.toNat_inj.mp h
    refine ⟨_,.seq (.yes ?_ (.seq (.assign rfl) .skip)) .skip,rfl⟩
    change some (s.word "left" == (0 : UInt64)) = some true
    simp [eq]
  · rw [if_neg h]
    have ne : s.word "left" ≠ 0 := fun he => h (UInt64.toNat_inj.mpr he)
    have pred := pred_exact s (by omega)
    have bound : remaining s - 1 < s.size "data" := by unfold admissible at hs; omega
    refine ⟨_,.seq (.no ?_ (.seq (.assign ?_) .skip)) .skip,rfl⟩
    · change some (s.word "left" == (0 : UInt64)) = some false
      simp [ne]
    · change (if (s.word "left" - 1).toNat < s.size "data" then
        some (s.cell "data" (s.word "left" - 1).toNat) else none) = _
      rw [pred,if_pos bound]
