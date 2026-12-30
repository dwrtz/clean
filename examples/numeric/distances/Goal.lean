open CLean.Numeric
-- Exact squared Euclidean distances between every pair of strided rows.
def requested : Spec :=
  ⟨.squared, [0], 1, [], 2, [⟨0,1,false⟩, ⟨2,0,false⟩], [⟨1,2,false⟩, ⟨2,0,false⟩]⟩
