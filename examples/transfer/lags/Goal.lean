open CLean.Scan

def requested : Spec := ⟨61, [
  ⟨.sum, .bin .sub (.bin .hi (.load 61) (.load 58)) (.bin .lo (.load 61) (.load 58))⟩,
  ⟨.maximum, .bin .sub (.bin .hi (.load 61) (.load 58)) (.bin .lo (.load 61) (.load 58))⟩,
  ⟨.sum, .bin .sub (.bin .hi (.load 61) (.load 0)) (.bin .lo (.load 61) (.load 0))⟩,
  ⟨.maximum, .bin .sub (.bin .hi (.load 61) (.load 0)) (.bin .lo (.load 61) (.load 0))⟩,
  ⟨.sum, .bin .sub (.bin .hi (.load 61) (.load 13)) (.bin .lo (.load 61) (.load 13))⟩,
  ⟨.maximum, .bin .sub (.bin .hi (.load 61) (.load 13)) (.bin .lo (.load 61) (.load 13))⟩]⟩
