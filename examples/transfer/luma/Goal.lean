open CLean.Scan

-- 8-bit luma samples, neutral chroma. Report the extrema, sum for
-- computing the mean, and number of samples outside [16,235].
def requested : Spec := ⟨0, [
  ⟨.minimum, .load 0⟩,
  ⟨.maximum, .load 0⟩,
  ⟨.sum, .load 0⟩,
  ⟨.sum, .bin .bor (.bin .lt (.load 0) (.lit 16)) (.bin .gt (.load 0) (.lit 235))⟩]⟩
