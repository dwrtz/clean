import NumericLibrary
open CLean.Numeric
def parsed : Spec := ⟨.squared, [0], 1, [], 2, [⟨0, 1, false⟩, ⟨2, 0, false⟩], [⟨1, 2, false⟩, ⟨2, 0, false⟩]⟩
def edits : List Edit := [.tile 64 32, .panel, .registers 16, .vector, .pipeline]

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC parsed edits
  · first | decide +kernel | fail "scalar graph differs from owner"
  · first | decide +kernel | fail "invalid layout"
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "illegal scheduling step"
  · first | decide +kernel | fail "scheduled C round trip"
