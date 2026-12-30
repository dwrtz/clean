open CLean.Scan

-- Development fixture. All outputs visit the same two-byte windows.
def inside : Expr := .bin .band (.bin .ge (.load 0) (.lit 10)) (.bin .le (.load 0) (.lit 17))
def older : Expr := .delay 99 (.delay 41 (.load 0))
def gate : Expr := .bin .gt (.load 1) older
def requested : Spec := ⟨1, [
  ⟨.sum, .pick inside (.pick gate (.bin .xor (.load 0) (.load 1)) (.lit 0)) (.lit 0)⟩,
  ⟨.maximum, .bin .add (.pick inside (.load 1) (.lit 0)) (.pick inside older (.lit 0))⟩,
  ⟨.minimum, .bin .hi older (.load 1)⟩]⟩
