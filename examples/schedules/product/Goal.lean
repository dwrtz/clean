open CLean.Product CLean.Product.Axis CLean.Grid

-- Each output dot product is an exact natural sum over the common dimension.
def requested : Spec := fun dims a b row col =>
  total (List.range (dims k)) fun t =>
    (a (row * dims k + t)).toNat * (b (t * dims j + col)).toNat
