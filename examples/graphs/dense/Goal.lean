open CLean.Graph

-- A row-major input times transposed weights, per-element bias, then ReLU.
def requested : Spec := .graph ⟨[
  .map .dense, .map (.input 0 .here), .map (.binary .add 0 1),
  .map (.literal 0), .map (.binary .max 2 3)], [4]⟩
