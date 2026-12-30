open CLean.Graph

-- The first output is half the sum of left and right. The second is half their difference.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 1 .here), .map (.binary .add 0 1),
  .map (.binary .sub 0 1), .map (.literal 2), .map (.binary .div 2 4),
  .map (.binary .div 3 4)], [5,6]⟩
