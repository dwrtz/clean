import ScanLibrary
open CLean.Scan
def beforeScan : Program := [⟨false, [(.load 0), (.lit 10), (.bin .eq 0 1), (.lit 32), (.bin .eq 0 3), (.lit 9), (.bin .ge 0 5), (.lit 13), (.bin .le 0 7), (.bin .band 6 8), (.bin .bor 4 9), (.delay 1 10), (.lit 0), (.bin .eq 10 12), (.bin .band 11 13)], [(.sum, 2), (.sum, 14)], none⟩]
def afterScan : Program := [⟨true, [(.lit 0), (.delay 1 0), (.lit 1), (.bin .band 1 2)], [(.sum, 0), (.sum, 3)], none⟩]
def steps : List Edit := [.unary (.load 0) (.bin .eq (.bin .bor (.bin .eq (.load 0) (.lit 32)) (.bin .band (.bin .ge (.load 0) (.lit 9)) (.bin .le (.load 0) (.lit 13)))) (.lit 0)) (.lit 1), .unary (.load 0) (.bin .bor (.bin .eq (.load 0) (.lit 32)) (.bin .band (.bin .ge (.load 0) (.lit 9)) (.bin .le (.load 0) (.lit 13)))) (.lit 0), .unary (.load 0) (.bin .eq (.load 0) (.lit 10)) (.lit 0)]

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
