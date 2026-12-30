open CLean.Numeric
-- Valid convolution. Flip both axes of the filter before summation.
def requested : Spec :=
  ⟨.dot, [0], 1, [2], 3,
   [⟨0,1,false⟩, ⟨2,1,false⟩, ⟨1,0,false⟩, ⟨3,0,false⟩],
   [⟨2,2,true⟩, ⟨3,0,true⟩]⟩
