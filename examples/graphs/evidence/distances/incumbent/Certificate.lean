open CLean.Graph CLean.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def plan : Plan := .one .plain
theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC plan original
  · first | decide +kernel | fail "illegal schedule or dispatch arm"
  · have same : requested = parsed := by decide +kernel
    rw [same]
    simp only [Source.render, parsed, plan]
    unfold CLean.Numeric.C.original CLean.Numeric.C.prologue
    apply matchText
    first | decide +kernel | fail "scheduled C round trip"
