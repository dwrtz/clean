open CLean.Numeric
-- C[i,h,j] contracts A[i,h,r,t,k] with B[r,t,k,j] on the three common axes.
def requested : Spec :=
  ⟨.dot, [0,1], 2, [3,4], 5,
   [⟨0,1,false⟩, ⟨1,2,false⟩, ⟨3,3,false⟩, ⟨4,4,false⟩, ⟨5,0,false⟩],
   [⟨3,5,false⟩, ⟨4,6,false⟩, ⟨5,7,false⟩, ⟨2,0,false⟩]⟩
