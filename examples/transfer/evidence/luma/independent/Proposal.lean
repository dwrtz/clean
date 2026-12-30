import ScanLibrary
open CLean.Scan
def beforeScan : Program := [⟨false, [(.load 0), (.lit 16), (.bin .lt 0 1), (.lit 235), (.bin .gt 0 3), (.bin .bor 2 4)], [(.minimum, 0), (.maximum, 0), (.sum, 0), (.sum, 5)], none⟩]
def afterScan : Program := [⟨true, [(.load 0)], [(.minimum, 0)], none⟩, ⟨true, [(.load 0)], [(.maximum, 0)], none⟩, ⟨true, [(.load 0)], [(.sum, 0)], none⟩, ⟨true, [(.lit 219), (.load 0), (.lit 16), (.bin .sub 1 2), (.bin .lt 0 3)], [(.sum, 4)], none⟩]
def steps : List Edit := [.unary (.load 0) (.bin .bor (.bin .lt (.load 0) (.lit 16)) (.bin .gt (.load 0) (.lit 235))) (.bin .lt (.lit 219) (.bin .sub (.load 0) (.lit 16)))]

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
