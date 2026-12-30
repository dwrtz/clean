open CLean.Graph

-- Five times the center minus its four clamped neighbors, in fixed order.
def requested : Spec := .graph ⟨[
  .map (.input 0 .here), .map (.input 0 .north), .map (.input 0 .south),
  .map (.input 0 .west), .map (.input 0 .east), .map (.literal 5),
  .map (.binary .mul 0 5), .map (.binary .sub 6 1), .map (.binary .sub 7 2),
  .map (.binary .sub 8 3), .map (.binary .sub 9 4)], [10]⟩
