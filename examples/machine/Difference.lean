theorem cl_difference_spec (x y : UInt64) : cl_difference x y + y = x := by
  unfold cl_difference
  exact UInt64.sub_add_cancel _ _
