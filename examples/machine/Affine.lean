theorem cl_affine_spec (x scale offset : UInt64) :
    cl_affine x scale offset - offset = x * scale := by
  unfold cl_affine
  exact UInt64.add_sub_cancel _ _
