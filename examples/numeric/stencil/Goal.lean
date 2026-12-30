open CLean.Numeric
-- Each voxel takes a weighted sum over the forward depth, row and column offsets.
-- The stored volume includes the halo. The output contains only valid windows.
def requested : Spec :=
  ⟨.binary32, [0,1], 2, [3,4], 5,
   [⟨0,1,false⟩, ⟨3,1,false⟩, ⟨1,2,false⟩, ⟨4,2,false⟩, ⟨2,0,false⟩, ⟨5,0,false⟩],
   [⟨3,3,false⟩, ⟨4,4,false⟩, ⟨5,0,false⟩]⟩
