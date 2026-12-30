open CLean.Graph

-- For each batch vector, dot it with each CSR row, preserving stored column order.
def requested : Spec := .graph ⟨[
  .map .sparse], [0]⟩
