-- Reproduce tests/epoch_cases.c through the extracted scan. The position
-- of each nonzero stamp is immaterial to the minimum (Epoch.eligible_iff).
open Epoch
def main : IO Unit := do
  for mask in [:64] do
    let mut total := 0
    for phase in [:7] do
      let stamps := (List.range 256).map fun i =>
        if i < 6 ∧ phase ≤ i ∧ mask.testBit i then i+1 else 0
      let released := ((List.range 5).filter fun i => decide (i+1 < floorStamp stamps)).length
      IO.println s!"{mask} {phase} {released-total} {released}"
      total := released
