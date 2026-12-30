open CLean.Graph

-- Complex radix-two butterfly (u + w*v, u - w*v), real then imaginary per result.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 1 .here), .map (.input 2 .here),
  .map (.input 3 .here), .map (.input 4 .here), .map (.input 5 .here),
  .map (.binary .mul 4 2), .map (.binary .mul 5 3), .map (.binary .sub 6 7),
  .map (.binary .mul 4 3), .map (.binary .mul 5 2), .map (.binary .add 9 10),
  .map (.binary .add 0 8), .map (.binary .add 1 11), .map (.binary .sub 0 8),
  .map (.binary .sub 1 11)], [12,13,14,15]⟩
