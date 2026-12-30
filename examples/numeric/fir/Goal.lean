open CLean.Numeric
-- Each output is one valid window. Tap zero multiplies the newest sample.
def requested : Spec :=
  ⟨.binary32, [], 0, [], 1, [⟨0,0,false⟩, ⟨1,0,false⟩], [⟨1,0,true⟩]⟩
