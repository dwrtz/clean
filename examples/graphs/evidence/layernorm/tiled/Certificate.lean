open CLean.Graph CLean.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def plan : Plan := .one (.rows false false 128 16 false)
theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC plan original
  · first | decide +kernel | fail "illegal schedule or dispatch arm"
  · have same : requested = parsed := by decide +kernel
    rw [same]
    simp only [Source.render, parsed, plan]
    skip
    apply matchText
    first | decide +kernel | fail "scheduled C round trip"
