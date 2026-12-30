open CLean.Graph

-- Return the elementwise products and subtract their row sum from plane zero.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 1 .here), .map (.binary .mul 0 1),
  .reduce .sum 2, .map (.binary .sub 0 3)], [2,4]⟩
