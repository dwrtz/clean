/-- Count the actual do-while iterations, including the unconditional
    first copy. The old six-thread threshold reserves five jobs even
    when this binary has at most three other workers. -/
theorem cl_legacy_spec (ready : UInt64) :
    let r := ready.toNat
    let n := (cl_legacy ready).toNat
    n = (if 0 < r ∧ r ≤ 64 then min 4 (max 1 (r - 5)) else 0) ∧
    (0 < r → r ≤ 64 → 1 ≤ n ∧ n ≤ 4 ∧ n ≤ r ∧
      ∀ i : Nat, 0 < i → i ≤ n → (i < n ↔ r - i ≥ 6 ∧ i < 4)) := by
  have h : (cl_legacy ready).toNat =
      if 0 < ready.toNat ∧ ready.toNat ≤ 64 then min 4 (max 1 (ready.toNat - 5)) else 0 := by
    unfold cl_legacy
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_ofNat]
    repeat' split
    all_goals simp_all <;> omega
  refine ⟨h, ?_⟩
  intro hpos hfit
  rw [h, if_pos ⟨hpos, hfit⟩]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i hi hlast
  omega
