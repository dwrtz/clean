import LoopNumeric

/-!
Finite binary32 round-to-nearest, ties-to-even. Values are signed integers
in units of 2^-149. Exact intermediate arguments use units of 2^-298,
which cover all products, sums and differences of finite values.
-/
namespace CLean.Rounding
set_option exponentiation.threshold 600

def scale : Nat := 2^149

/-- A nonnegative finite binary32 magnitude in units of 2^-149.
    e=0 covers both subnormals and the lowest normal exponent. -/
def Finite (n : Nat) : Prop :=
  ∃ m e : Nat, m < 2^24 ∧ e ≤ 253 ∧ (e = 0 ∨ 2^23 ≤ m) ∧ n = m * 2^e

def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

theorem magnitude (negative : Bool) (n : Nat) : (signed negative n).natAbs = n := by
  cases negative <;> simp [signed]

/-- Decode finite bit patterns to exact integer values. Zeros compare
    equal regardless of sign. Nonfinite inputs are excluded. -/
def decode (bits : UInt32) : Option Int :=
  let fraction := bits.toNat % 2^23
  let exponent := bits.toNat / 2^23 % 256
  let sign := decide (2^31 ≤ bits.toNat)
  if exponent = 255 then none else
  if exponent = 0 then some (signed sign fraction)
  else some (signed sign ((2^23 + fraction) * 2^(exponent - 1)))

theorem decode_finite {bits : UInt32} {v : Int} (h : decode bits = some v) :
    Finite v.natAbs := by
  have frac := Nat.mod_lt bits.toNat (show 0 < 2^23 by decide)
  have exp := Nat.mod_lt (bits.toNat / 2^23) (show 0 < 256 by decide)
  unfold decode at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · rw [← Option.some.inj h, magnitude]
    exact ⟨bits.toNat % 2^23,0, by omega, by decide, .inl rfl, by simp⟩
  · rw [← Option.some.inj h, magnitude]
    exact ⟨_,_, by omega, by omega, .inr (by omega), rfl⟩

/-- Nearest integer to n/d using the parity of the retained low bit. -/
def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r < d ∨ (2*r = d ∧ q % 2 = 0) then q else q + 1

theorem tie_even {n d : Nat} (h : 2*(n % d) = d) : nearest n d % 2 = 0 := by
  unfold nearest
  dsimp only
  split <;> omega

theorem nearest_error (n d : Nat) (hd : 0 < d) :
    2*n ≤ 2*(nearest n d*d) + d ∧ 2*(nearest n d*d) ≤ 2*n + d := by
  have splitAt := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at splitAt
  have rem := Nat.mod_lt n hd
  unfold nearest
  dsimp only
  split
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Below the first normal binade the step remains one subnormal unit.
    Above it retain 24 significant bits including the implicit one. -/
def shift (n : Nat) := n.log2 - 172
def ulp (n : Nat) := 2^(shift n) * scale
def rounded (n : Nat) := nearest n (ulp n) * 2^(shift n)

theorem spacing (n : Nat) :
    n < 2^24 * ulp n ∧ (shift n = 0 ∨ 2^23 * ulp n ≤ n) := by
  unfold ulp scale shift
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  constructor
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  · by_cases h : n = 0
    · simp [h]
    by_cases k : n.log2 ≤ 172
    · exact Or.inl (by omega)
    · exact Or.inr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.log2_self_le h))

theorem ulp_pos (n : Nat) : 0 < ulp n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)

theorem significand (n : Nat) :
    nearest n (ulp n) ≤ 2^24 ∧ (shift n = 0 ∨ 2^23 ≤ nearest n (ulp n)) := by
  obtain ⟨hi,lo⟩ := spacing n
  have top := (Nat.div_lt_iff_lt_mul (ulp_pos n)).mpr hi
  have base : shift n = 0 ∨ 2^23 ≤ n / ulp n :=
    lo.imp_right (Nat.le_div_iff_mul_le (ulp_pos n)).mpr
  unfold nearest
  dsimp only
  split <;> omega

/-- Halfway between the largest finite magnitude and the next binade.
    At this tie the rounded significand is even and overflows. -/
def threshold : Nat := 2^426 - 2^401

theorem below_threshold (n : Nat) : rounded n < 2^277 ↔ n < threshold := by
  unfold threshold rounded
  obtain ⟨upper,lower⟩ := significand n
  by_cases low : shift n < 253
  · have e : n.log2 + 1 ≤ 425 := by unfold shift at low; omega
    have bound := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) e)
    have value := Nat.mul_le_mul upper (Nat.pow_le_pow_right (n := 2) (by decide)
      (show shift n ≤ 252 by omega))
    omega
  by_cases high : 253 < shift n
  · have e : 426 ≤ n.log2 := by unfold shift at high; omega
    have pos : n ≠ 0 := by intro z; simp [z] at e
    have bound := (Nat.le_log2 pos).mp e
    have sig : 2^23 ≤ nearest n (ulp n) := by omega
    have value := Nat.mul_le_mul sig (Nat.pow_le_pow_right (n := 2) (by decide) (show 254 ≤ shift n by omega))
    omega
  have e : shift n = 253 := by omega
  have unit : ulp n = 2^402 := by rw [ulp,e]; rfl
  rw [e,unit,nearest]
  split <;> omega

theorem rounded_finite {n : Nat} (h : n < threshold) : Finite (rounded n) := by
  obtain ⟨upper,lower⟩ := significand n
  have fits := (below_threshold n).mpr h
  have positive : n = 0 ∨ n.log2 < 426 := by
    by_cases zero : n = 0
    · exact Or.inl zero
    · exact Or.inr ((Nat.log2_lt zero).mpr (by unfold threshold at h; omega))
  have e : shift n ≤ 253 := by
    unfold shift
    rcases positive with h | h
    · simp [h]
    · omega
  by_cases carry : nearest n (ulp n) = 2^24
  · have small : shift n + 1 ≤ 253 := by
      apply Decidable.byContradiction; intro bad
      rw [rounded,carry, show shift n = 253 by omega] at fits
      exact Nat.lt_irrefl _ fits
    refine ⟨2^23,shift n + 1,by decide,small,.inr (by decide),?_⟩
    rw [rounded,carry,← Nat.pow_add,← Nat.pow_add,show 24 + shift n = 23 + (shift n + 1) by omega]
  · exact ⟨nearest n (ulp n),shift n,by omega,e,lower,rfl⟩

def result (x : Int) : Int := signed (decide (x < 0)) (rounded x.natAbs)

def round32 (x : Int) : Option Int :=
  if (result x).natAbs < 2^277 then some (result x) else none

theorem finite_iff (x : Int) : (round32 x).isSome = true ↔ x.natAbs < threshold := by
  simp only [round32,result,magnitude,below_threshold]
  split <;> simp_all

theorem underflow {x : Int} (h : x.natAbs ≤ 2^148) : round32 x = some 0 := by
  have e : shift x.natAbs = 0 := by
    by_cases zero : x.natAbs = 0
    · simp [shift,zero]
    have bound := (Nat.log2_lt (k:=149) zero).mpr (by omega)
    unfold shift
    omega
  have near : nearest x.natAbs (ulp x.natAbs) = 0 := by
    rw [ulp,e,nearest]
    simp only [Nat.pow_zero,Nat.one_mul,scale]
    split <;> omega
  simp [round32,result,rounded,near,signed]

theorem round_finite {x v : Int} (h : round32 x = some v) : Finite v.natAbs := by
  have bound := (finite_iff x).mp (by rw [h]; rfl)
  unfold round32 at h
  split at h
  · rw [← Option.some.inj h, result, magnitude]
    exact rounded_finite bound
  · contradiction

/-- The error is at most half one step at the exponent of the exact
    intermediate. Expressed in units of 2^-298, including gradual underflow. -/
theorem half_ulp (x : Int) :
    2 * (result x * scale - x).natAbs ≤ ulp x.natAbs := by
  have h := nearest_error x.natAbs (ulp x.natAbs) (ulp_pos x.natAbs)
  have eq : nearest x.natAbs (ulp x.natAbs) * ulp x.natAbs = rounded x.natAbs * scale := by
    rw [rounded,Nat.mul_assoc]; rfl
  rw [eq] at h
  change 2*x.natAbs ≤ 2*(rounded x.natAbs * scale) + ulp x.natAbs ∧
    2*(rounded x.natAbs * scale) ≤ 2*x.natAbs + ulp x.natAbs at h
  unfold result signed
  simp only [decide_eq_true_eq]
  split
  · rw [Int.neg_mul,← Int.natCast_mul]
    omega
  · rw [← Int.natCast_mul]
    omega

def add (x y : Option Int) : Option Int := do
  round32 (((← x) + (← y)) * scale)

def sub (x y : Option Int) : Option Int := do
  round32 (((← x) - (← y)) * scale)

def mul (x y : Option Int) : Option Int := do
  round32 ((← x) * (← y))

def ops : Vector.Ops (Option Int) := ⟨add,sub,mul⟩

def sumInput (a x y : Int) := (y + result (a*x)) * scale

private theorem compose {a x y : Int} {m s : Nat} (hm : (a*x).natAbs < threshold)
    (hs : (sumInput a x y).natAbs < threshold)
    (h1 : 2 * (result (a*x) * scale - a*x).natAbs ≤ m)
    (h2 : 2 * (result (sumInput a x y) * scale - sumInput a x y).natAbs ≤ s) :
    ∃ v, ops.add (some y) (ops.mul (some a) (some x)) = some v ∧ Finite v.natAbs ∧
      2 * (v * scale - (y * scale + a*x)).natAbs ≤ m + s := by
  have success (z : Int) (h : z.natAbs < threshold) : round32 z = some (result z) := by
    simp only [round32,result,magnitude,below_threshold,if_pos h]
  have product : ops.mul (some a) (some x) = some (result (a*x)) := success _ hm
  have total := success _ hs
  refine ⟨result (sumInput a x y),?_,round_finite total,?_⟩
  · rw [product]
    exact total
  · have eq : sumInput a x y = y * scale + result (a*x) * scale := Int.add_mul _ _ _
    rw [show result (sumInput a x y) * scale - sumInput a x y =
      result (sumInput a x y) * scale - (y * scale + result (a*x) * scale) from
      congrArg (result (sumInput a x y) * scale - ·) eq] at h2
    omega

theorem axpy {a x y : Int} (hm : (a*x).natAbs < threshold)
    (hs : (sumInput a x y).natAbs < threshold) :
    ∃ v, ops.add (some y) (ops.mul (some a) (some x)) = some v ∧ Finite v.natAbs ∧
      2 * (v * scale - (y * scale + a*x)).natAbs ≤
        ulp (a*x).natAbs + ulp (sumInput a x y).natAbs := by
  exact compose hm hs (half_ulp _) (half_ulp _)

/-- Integer distance avoids any conversion through host floating point. -/
def distance (x y : Nat) := (x - y) + (y - x)

private theorem best_grid (n d k : Nat) (hd : 0 < d) :
    distance (nearest n d * d) n ≤ distance (k*d) n := by
  have err := nearest_error n d hd
  unfold distance
  rcases Nat.lt_trichotomy (nearest n d) k with h | h | h
  · have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    omega
  · rw [h]; exact Nat.le_refl _
  · have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    omega

/-- Every finite number either lies on the chosen grid or lies below
    its lower normal edge. This covers unequal spacing across binades. -/
theorem closest (n : Nat) {v : Nat} (admissible : Finite v) :
    distance (rounded n * scale) n ≤ distance (v * scale) n := by
  obtain ⟨m,e,top,_,_,rfl⟩ := admissible
  have grid (k : Nat) :
      distance (rounded n * scale) n ≤ distance (k * ulp n) n := by
    rw [rounded,Nat.mul_assoc]
    exact best_grid _ _ k (ulp_pos n)
  by_cases h : shift n ≤ e
  · have factor : m * 2^e * scale = m * 2^(e - shift n) * ulp n := by
      rw [ulp, ← Nat.mul_assoc, Nat.mul_assoc m (2^(e - shift n)), ← Nat.pow_add,
        Nat.sub_add_cancel h]
    rw [factor]
    apply grid
  · have step : e + 1 ≤ shift n := by omega
    have lo := (spacing n).2.resolve_left (by omega)
    have floor : m * 2^e * scale ≤ 2^23 * ulp n := by
      rw [ulp,← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      have le := Nat.mul_le_mul_right (2^e) (Nat.le_of_lt top)
      exact Nat.le_trans le (by
        rw [← Nat.pow_add,← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.le_trans (grid (2^23))
    unfold distance
    omega

private theorem abs_gap (a b : Int) : distance a.natAbs b.natAbs ≤ (a-b).natAbs := by
  unfold distance
  omega

private theorem signed_gap (x : Int) (v : Nat) :
    (signed (decide (x < 0)) v - x).natAbs = distance v x.natAbs := by
  unfold distance signed
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem signed_mul (b : Bool) (v : Nat) : signed b v * scale = signed b (v*scale) := by
  cases b <;> simp [signed, Int.neg_mul]

/-- For every successful rounded operation, the result is at least as
    close to its exact input as every finite binary32 value. -/
theorem nearest_finite {x y : Int} (ok : round32 x = some y) {v : Int}
    (admissible : Finite v.natAbs) :
    (y * scale - x).natAbs ≤ (v * scale - x).natAbs := by
  have best := closest x.natAbs admissible
  unfold round32 at ok
  split at ok
  · rw [← Option.some.inj ok, result, signed_mul, signed_gap]
    apply Nat.le_trans best
    simpa [Int.natAbs_mul] using abs_gap (v*scale) x
  · cases ok

/-- The endpoint 2^(k+173) is exactly representable. Up to that
    endpoint, rounding stays within the same envelope and the spacing
    from the *lower* binade bounds the error. -/
theorem envelope {z : Int} {k : Nat} (h : z.natAbs ≤ 2^(k+173)) (hk : k ≤ 252) :
    (result z).natAbs ≤ 2^(k+24) ∧
    2 * (result z * scale - z).natAbs ≤ 2^k * scale := by
  have edge : Finite (2^(k+24)) :=
    ⟨2^23,k+1,by decide,by omega,.inr (by decide),by
      rw [← Nat.pow_add,show k+24 = 23+(k+1) by omega]⟩
  have eq : 2^(k+24) * scale = 2^(k+173) := by
    rw [scale,← Nat.pow_add]
  have best := closest z.natAbs edge
  unfold distance at best
  rw [eq] at best
  constructor
  · rw [result, magnitude]
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < scale)
    rw [eq]
    omega
  · by_cases strict : z.natAbs < 2^(k+173)
    · have shift_le : shift z.natAbs ≤ k := by
        by_cases zero : z.natAbs = 0
        · simp [shift,zero]
        have bound := (Nat.log2_lt zero).mpr strict
        unfold shift
        omega
      exact Nat.le_trans (half_ulp z)
        (Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) shift_le))
    · rw [result, signed_mul, signed_gap]
      unfold distance
      omega

/-- For |a|, |x|, |y| ≤ 1 the product and sum are always finite.
    Absolute forward error is at most 3 * 2^-25 in real units. -/
theorem unit_axpy {a x y : Int} (ha : a.natAbs ≤ scale) (hx : x.natAbs ≤ scale)
    (hy : y.natAbs ≤ scale) :
    ∃ v, ops.add (some y) (ops.mul (some a) (some x)) = some v ∧ Finite v.natAbs ∧
      (v * scale - (y * scale + a*x)).natAbs ≤ 3 * 2^273 := by
  have prod : (a*x).natAbs ≤ 2^(125+173) := by
    rw [Int.natAbs_mul]
    change _ ≤ scale * scale
    exact Nat.mul_le_mul ha hx
  obtain ⟨small,em⟩ := envelope prod (by decide)
  have sum : (sumInput a x y).natAbs ≤ 2^(126+173) := by
    rw [sumInput,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right scale (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hy small))
  have es := (envelope sum (by decide)).2
  obtain ⟨v,eq,valid,err⟩ := compose (Nat.lt_of_le_of_lt prod (by decide))
    (Nat.lt_of_le_of_lt sum (by decide)) em es
  exact ⟨v,eq,valid,Nat.le_of_mul_le_mul_left err (by decide : 0 < 2)⟩

end CLean.Rounding
