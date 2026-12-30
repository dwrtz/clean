open CLean.Numeric
-- Rows, columns, depth. Both row pitches are supplied at runtime.
def requested : Spec :=
  ⟨.dot, [0], 1, [], 2, [⟨0,1,false⟩, ⟨2,0,false⟩], [⟨2,2,false⟩, ⟨1,0,false⟩]⟩
