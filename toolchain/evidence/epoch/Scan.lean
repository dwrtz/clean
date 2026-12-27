namespace Epoch

-- Extracted from the individual SC samples in scan and the branch that
-- unlinks and frees a retired generation in cm_collect. The C loop has
-- exactly 256 iterations. These definitions also describe list prefixes.
def step (low stamp : Nat) : Nat :=
  if stamp ≠ 0 ∧ stamp < low then stamp else low

def floorStamp (samples : List Nat) : Nat :=
  samples.foldl step 18446744073709551615

def eligible (retired : Nat) (samples : List Nat) : Prop :=
  retired < floorStamp samples

end Epoch
