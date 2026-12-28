/-- Reject noisy near-ties, CPU regressions and a badly regressed task,
    even if aggregate throughput is high. Ratios are in basis points. -/
theorem cl_promote_spec (wall cpu worst wins : UInt64) :
    cl_promote wall cpu worst wins ≠ 0 ↔
      10200 ≤ wall.toNat ∧ 10000 ≤ cpu.toNat ∧
        8500 ≤ worst.toNat ∧ 53 ≤ wins.toNat := by
  unfold cl_promote
  simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat]
  repeat' split
  all_goals simp_all <;> omega
