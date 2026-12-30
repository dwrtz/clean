import NumericLibrary
open CLean.Numeric
def parsed : Spec := ⟨.dot, [0, 1], 2, [3, 4], 5, [⟨0, 1, false⟩, ⟨1, 2, false⟩, ⟨3, 3, false⟩, ⟨4, 4, false⟩, ⟨5, 0, false⟩], [⟨3, 5, false⟩, ⟨4, 6, false⟩, ⟨5, 7, false⟩, ⟨2, 0, false⟩]⟩
def edits : List Edit := [.rows [1, 0], .reduce [4, 3], .tile 64 32, .panel, .registers 16, .vector, .pipeline]

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC parsed edits
  · first | decide +kernel | fail "scalar graph differs from owner"
  · first | decide +kernel | fail "invalid layout"
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "illegal scheduling step"
  · first | decide +kernel | fail "scheduled C round trip"
