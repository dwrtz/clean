open CLean.Graph

-- Even outputs copy a pixel. Odd outputs interpolate to the next pixel or clamp.
def requested : Spec := .graph ⟨[
  .map (.input 0 .half), .map (.input 0 .halfNext), .map .odd, .map (.literal 2),
  .map (.binary .sub 1 0), .map (.binary .mul 4 2), .map (.binary .div 5 3),
  .map (.binary .add 0 6)], [7]⟩
