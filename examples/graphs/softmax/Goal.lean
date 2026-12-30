open CLean.Graph

-- Row-wise stable softmax with a left fold over separately rounded exponentials.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .reduce .max 0, .map (.binary .sub 0 1),
  .map (.unary .exp 2), .reduce .sum 3, .map (.binary .div 3 4)], [5]⟩
