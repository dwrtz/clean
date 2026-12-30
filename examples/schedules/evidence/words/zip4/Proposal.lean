import ScanLibrary
open CLean.Scan
def original : Program := [⟨false, [(.load 0), (.lit 10), (.bin .eq 0 1), (.lit 32), (.bin .eq 0 3), (.lit 9), (.bin .ge 0 5), (.lit 13), (.bin .le 0 7), (.bin .band 6 8), (.bin .bor 4 9), (.delay 1 10), (.lit 0), (.bin .eq 10 12), (.bin .band 11 13)], [(.sum, 2), (.sum, 14)], none⟩]
def graph : Pass := ⟨true, [(.load 0), (.lit 10), (.bin .eq 0 1), (.lit 32), (.bin .eq 0 3), (.lit 9), (.bin .ge 0 5), (.lit 13), (.bin .le 0 7), (.bin .band 6 8), (.bin .bor 4 9), (.delay 1 10), (.lit 0), (.bin .eq 10 12), (.bin .band 11 13)], [(.sum, 2), (.sum, 14)], none⟩
def plan : Tiles.Plan := ⟨[0, 1, 2, 3], true, false⟩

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
