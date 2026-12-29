import Simd

namespace CLean.Simd

/-- Fault-suppressing byte load. Only enabled lanes have read obligations. -/
def masked64 (xs : List UInt8) (enable : UInt64) (fill : UInt8) :=
  List.ofFn fun i : Fin 64 =>
    if enable.toNat.testBit i then xs[i.val]?.getD 0 else fill

theorem maskedExact (xs : List UInt8) (mask : UInt64) (fill : UInt8)
    (fits : xs.length ≤ 64) (bits : ∀ i, mask.toNat.testBit i = decide (i < xs.length)) :
    (∀ i < 64, mask.toNat.testBit i → i < xs.length) ∧
    masked64 xs mask fill = xs ++ List.replicate (64-xs.length) fill := by
  refine ⟨by simp [bits],?_⟩
  apply List.ext_getElem
  · simp [masked64]; omega
  intro i left right
  simp only [masked64, List.getElem_ofFn, bits, decide_eq_true_eq]
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h, if_pos h, List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem_append_right (by omega), if_neg h, List.getElem_replicate]

end CLean.Simd
