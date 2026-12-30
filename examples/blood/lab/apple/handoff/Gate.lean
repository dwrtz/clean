/-- At the top of tree_drain a worker either has no previous batch or
    owns a live slot. Specify even the invalid return from active = 0.
    The valid cases never wrap and remove exactly the returning worker. -/
theorem cl_after_spec (active returning : UInt64) :
    let a := active.toNat
    let r := returning.toNat
    let next := (cl_after active returning).toNat
    next = (if r = 0 then a else if a = 0 then 2^64 - 1 else a - 1) ∧
    (r ≤ 1 → r ≤ a → next + r = a ∧ next ≤ a) := by
  have h : (cl_after active returning).toNat =
      if returning.toNat = 0 then active.toNat
      else if active.toNat = 0 then 2^64 - 1 else active.toNat - 1 := by
    unfold cl_after
    have bound := UInt64.toNat_lt active
    simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat]
    repeat' split
    all_goals simp only [UInt64.toNat_sub, UInt64.toNat_ofNat] at * <;> omega
  refine ⟨h, ?_⟩
  intro one live
  rw [h]
  repeat' split
  all_goals omega

/-- 0 returns, 1 waits and rechecks under the lock, 2 claims work.
    Even after returning our own batch, an active peer and an empty
    queue must lead to another wait, never retirement. -/
theorem cl_poll_spec (ready active : UInt64) :
    (cl_poll ready active).toNat =
      (if ready.toNat = 0 then if active.toNat = 0 then 0 else 1 else 2) ∧
    ∀ returning : UInt64, returning.toNat ≤ 1 → returning.toNat ≤ active.toNat →
      let action := (cl_poll ready (cl_after active returning)).toNat
      (action = 0 ↔ ready.toNat = 0 ∧ active.toNat = returning.toNat) ∧
      (action = 1 ↔ ready.toNat = 0 ∧ returning.toNat < active.toNat) ∧
      (action = 2 ↔ 0 < ready.toNat) := by
  have poll (a : UInt64) : (cl_poll ready a).toNat =
      if ready.toNat = 0 then if a.toNat = 0 then 0 else 1 else 2 := by
    unfold cl_poll
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat]
    repeat' split
    all_goals simp_all <;> omega
  refine ⟨poll active, ?_⟩
  intro returning one live
  have exactReturn := (cl_after_spec active returning).2 one live
  dsimp only
  rw [poll]
  repeat' split
  all_goals omega
