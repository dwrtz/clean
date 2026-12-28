theorem cl_step_spec (prev b : UInt64) :
    cl_step prev b = if prev = 0 then 1 else if b < 128 then 1 else if b < 192 then 0 else 1 := by
  simp [cl_step]

theorem cl_skip_spec (high cont carry : UInt64) :
    cl_skip high cont carry = cont &&& ((high <<< 1) ||| carry) := by
  unfold cl_skip
  have step : high + high = high <<< 1 := by bv_decide
  rw [step]
