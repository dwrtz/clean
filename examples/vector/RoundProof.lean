import Arithmetic
import Rounding

namespace Axpy

open CLean.Rounding CLean.Loop CLean.Vector

/-- Interpret the input buffers as raw binary32 words. Nonfinite and
    overflowing lanes are outside this numerical postcondition. -/
def input (bits : Heap UInt32) : Heap (Option Int) :=
  fun b i => decode (bits b i)

variable {n i : Nat} {bits : Heap UInt32} {alpha : UInt32} {a x y : Int}

def Accurate (a x y : Int) (out : Option Int) :=
  ∃ v, out = some v ∧ Finite v.natAbs ∧
    2 * (v * scale - (y * scale + a*x)).natAbs ≤
      ulp (a*x).natAbs + ulp (sumInput a x y).natAbs

theorem laneBound (size : n ≤ 65536) (lane : i < n)
    (ha : decode alpha = some a) (hx : decode (bits 0 i) = some x)
    (hy : decode (bits 1 i) = some y)
    (hm : (a*x).natAbs < threshold) (hs : (sumInput a x y).natAbs < threshold) :
    Accurate a x y (CLean.Vector.run ops (fun _ => decode alpha)
      Arithmetic.cl_axpy n 1 (input bits) 1 i) := by
  have same := (Arithmetic.cl_axpy_spec ops (decode alpha) (input bits) size).2.1 i lane
  rw [same]
  simp only [input,ha,hx,hy]
  exact axpy hm hs

theorem batchedBound (size : n ≤ 65536) (lane : i < n) (width : Nat) (hw : 0 < width)
    (ha : decode alpha = some a) (hx : decode (bits 0 i) = some x)
    (hy : decode (bits 1 i) = some y)
    (hm : (a*x).natAbs < threshold) (hs : (sumInput a x y).natAbs < threshold) :
    Accurate a x y (vectorized ops (fun _ => decode alpha)
      Arithmetic.cl_axpy n 1 width (input bits) 1 i) := by
  rw [(Arithmetic.cl_axpy_spec ops (decode alpha) (input bits) size).2.2.2 width hw]
  exact laneBound size lane ha hx hy hm hs

/-- Unit-bounded inputs need no additional overflow hypotheses.
    The absolute error per lane is at most 3 * 2^-25. -/
theorem unitBound (size : n ≤ 65536) (lane : i < n) (width : Nat) (hw : 0 < width)
    (ha : decode alpha = some a) (hx : decode (bits 0 i) = some x)
    (hy : decode (bits 1 i) = some y)
    (ba : a.natAbs ≤ scale) (bx : x.natAbs ≤ scale) (by' : y.natAbs ≤ scale) :
    ∃ v, vectorized ops (fun _ => decode alpha)
      Arithmetic.cl_axpy n 1 width (input bits) 1 i = some v ∧ Finite v.natAbs ∧
      (v * scale - (y * scale + a*x)).natAbs ≤ 3 * 2^273 := by
  have correct := Arithmetic.cl_axpy_spec ops (decode alpha) (input bits) size
  rw [correct.2.2.2 width hw, correct.2.1 i lane]
  simp only [input,ha,hx,hy]
  exact unit_axpy ba bx by'

end Axpy
