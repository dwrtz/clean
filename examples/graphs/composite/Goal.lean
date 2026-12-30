open CLean.Graph

-- Mix two planes with alpha equal to the absolute value of plane two.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 1 .here), .map (.input 2 .here),
  .map (.unary .abs 2), .map (.literal 1), .map (.binary .sub 4 3),
  .map (.binary .mul 0 3), .map (.binary .mul 1 5), .map (.binary .add 6 7)], [8]⟩
