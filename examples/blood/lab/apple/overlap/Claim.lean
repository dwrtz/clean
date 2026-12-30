/-- Even a failed CPU-count query must leave the calling worker.
    At most four workers, including the producer, may do file I/O. -/
theorem cl_lanes_spec (online : UInt64) :
    (cl_lanes online).toNat = min 4 (max 1 online.toNat) := by
  unfold cl_lanes
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat]
  repeat' split
  all_goals try simp only [UInt64.toNat_ofNat]
  all_goals omega

/-- Reserve one job per other unoccupied worker when possible, taking
    at least one and at most four. Reject impossible states. -/
theorem cl_claim_spec (ready active : UInt64) :
    let n := (cl_claim ready active).toNat
    let r := ready.toNat
    let a := active.toNat
    (n = if 0 < r ∧ r ≤ 64 ∧ a < 4 then min 4 (max 1 (r - (3 - a))) else 0) ∧
    (0 < r → r ≤ 64 → a < 4 →
      1 ≤ n ∧ n ≤ 4 ∧ n ≤ r ∧ min (r - 1) (3 - a) ≤ r - n) := by
  have h : (cl_claim ready active).toNat =
      if 0 < ready.toNat ∧ ready.toNat ≤ 64 ∧ active.toNat < 4
      then min 4 (max 1 (ready.toNat - (3 - active.toNat))) else 0 := by
    unfold cl_claim
    simp only [ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj, UInt64.toNat_sub, UInt64.toNat_ofNat]
    repeat' split
    all_goals simp only [UInt64.toNat_sub, UInt64.toNat_ofNat] at * <;> omega
  refine ⟨h, ?_⟩
  intro nonempty fits busy
  rw [h, if_pos ⟨nonempty, fits, busy⟩]
  omega
