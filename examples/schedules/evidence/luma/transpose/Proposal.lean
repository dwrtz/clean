import ScanLibrary
open CLean.Scan
def original : Program := [⟨false, [(.load 0), (.lit 16), (.bin .lt 0 1), (.lit 235), (.bin .gt 0 3), (.bin .bor 2 4)], [(.minimum, 0), (.maximum, 0), (.sum, 0), (.sum, 5)], none⟩]
def graph : Pass := ⟨true, [(.load 0), (.lit 16), (.bin .lt 0 1), (.lit 235), (.bin .gt 0 3), (.bin .bor 2 4)], [(.minimum, 0), (.maximum, 0), (.sum, 0), (.sum, 5)], none⟩
def plan : Tiles.Plan := ⟨[0, 2, 1, 3], false, false⟩

theorem accepted : Tiles.Contract requested inputC outputC := by
  apply Tiles.certify requested inputC outputC original graph plan []
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "invalid scalar graph"
  · first | decide +kernel | fail "independent goal mismatch"
  · first | decide +kernel | fail "invalid tile extent"
  · first | decide +kernel | fail "tile omits or duplicates a block"
  · first | decide +kernel | fail "reordered history update"
  · first | decide +kernel | fail "out of bounds load, guard or register"
  · rfl
  · first | decide +kernel | fail "changed output expression"
  · first | decide +kernel | fail "scheduled C round trip"
