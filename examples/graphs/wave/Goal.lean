open CLean.Graph

-- Leapfrog step with a clamped Laplacian and squared Courant number 1/4.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 1 .here), .map (.input 0 .west),
  .map (.input 0 .east), .map (.input 0 .north), .map (.input 0 .south),
  .map (.literal 2), .map (.literal 4), .map (.binary .add 2 3),
  .map (.binary .add 4 5), .map (.binary .add 8 9), .map (.binary .mul 7 0),
  .map (.binary .sub 10 11), .map (.binary .div 12 7), .map (.binary .mul 6 0),
  .map (.binary .sub 14 1), .map (.binary .add 15 13)], [16]⟩
