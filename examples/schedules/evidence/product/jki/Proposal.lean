import MatrixLibrary
open CLean.Product

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC [.j, .k, .i]
  · first | rfl | fail "wrong scalar specification"
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "axes must form a permutation"
  · first | decide +kernel | fail "matrix C round trip"
