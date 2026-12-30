import ScanLibrary
open CLean.Scan
def original : Program := [⟨false, [(.load 61), (.load 58), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩, ⟨false, [(.load 61), (.load 0), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩, ⟨false, [(.load 61), (.load 13), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩]
def graph : Pass := ⟨true, [(.load 61), (.load 58), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3), (.load 0), (.bin .hi 0 5), (.bin .lo 0 5), (.bin .sub 6 7), (.load 13), (.bin .hi 0 9), (.bin .lo 0 9), (.bin .sub 10 11)], [(.sum, 4), (.maximum, 4), (.sum, 8), (.maximum, 8), (.sum, 12), (.maximum, 12)], none⟩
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
