open CLean.Graph

-- Subtract the row mean and divide by sqrt(population variance + 2^-16).
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map .width, .reduce .sum 0, .map (.binary .div 2 1),
  .map (.binary .sub 0 3), .map (.binary .mul 4 4), .reduce .sum 5,
  .map (.binary .div 6 1), .map (.literal 1), .map (.literal 65536),
  .map (.binary .div 8 9), .map (.binary .add 7 10), .map (.unary .sqrt 11),
  .map (.binary .div 4 12)], [13]⟩
