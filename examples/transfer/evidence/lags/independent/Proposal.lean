import ScanLibrary
open CLean.Scan
def beforeScan : Program := [⟨false, [(.load 61), (.load 58), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩, ⟨false, [(.load 61), (.load 0), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩, ⟨false, [(.load 61), (.load 13), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4), (.maximum, 4)], none⟩]
def afterScan : Program := [⟨true, [(.load 61), (.load 58), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4)], none⟩, ⟨true, [(.load 61), (.load 58), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.maximum, 4)], none⟩, ⟨true, [(.load 61), (.load 0), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4)], none⟩, ⟨true, [(.load 61), (.load 0), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.maximum, 4)], none⟩, ⟨true, [(.load 61), (.load 13), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.sum, 4)], none⟩, ⟨true, [(.load 61), (.load 13), (.bin .hi 0 1), (.bin .lo 0 1), (.bin .sub 2 3)], [(.maximum, 4)], none⟩]
def steps : List Edit := []

#eval show IO Unit from do
  if let some (step, byte) := counterexample steps then
    IO.println ("refuted edit " ++ toString step ++ " at byte " ++ toString byte)

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC beforeScan afterScan steps
  · first | decide +kernel | fail "input C round trip"
  · first | decide +kernel | fail "candidate C round trip"
  · first | decide +kernel | fail "invalid reference loads or registers"
  · first | decide +kernel | fail "invalid candidate loads, registers or skipped state"
  · first | decide +kernel | fail "scalar input differs from independent goal"
  · first | decide +kernel | fail "unjustified expression rewrite"
  · first | decide +kernel | fail "candidate sinks or order differ from certified edits"
