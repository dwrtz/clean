open CLean.Scan

-- C locale, all bytes permitted. A word starts on a nonseparator
-- preceded by a separator or the beginning of the input.
def sep : Expr := .bin .bor (.bin .eq (.load 0) (.lit 32))
  (.bin .band (.bin .ge (.load 0) (.lit 9)) (.bin .le (.load 0) (.lit 13)))
def requested : Spec := ⟨0, [
  ⟨.sum, .bin .eq (.load 0) (.lit 10)⟩,
  ⟨.sum, .bin .band (.delay 1 sep) (.bin .eq sep (.lit 0))⟩]⟩
