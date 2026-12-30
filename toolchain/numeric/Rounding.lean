import Init
namespace CLean.Numeric.Float32

/- Finite binary32. Inputs are in units of 2^-149. Products, the exact
   reference sum, and the accumulator are in units of 2^-298. The caller
   excludes overflow. This includes gradual underflow and either sign. -/
def decode (bits : UInt32) : Int :=
  let e := (bits.toNat / 2^23) % 256
  let m : Nat := bits.toNat % 2^23
  let v : Nat := if e = 0 then m else (2^23 + m) * 2^(e-1)
  if bits.toNat < 2^31 then v else -(v : Int)

def spacing (x : Int) : Int := 2 ^ (max 149 (x.natAbs.log2 - 23))

def nearest (x u : Int) :=
  let q := x / u
  let r := x % u
  if 2*r < u ∨ (2*r = u ∧ q%2 = 0) then u*q else u*q + u

def round (x : Int) := nearest x (spacing x)

theorem ties (x u : Int) (tie : 2*(x%u) = u) :
    nearest x u = if (x/u)%2 = 0 then u*(x/u) else u*(x/u)+u := by
  simp [nearest,tie]

theorem halfUlp (x : Int) :
    -spacing x ≤ 2*(round x - x) ∧ 2*(round x - x) ≤ spacing x := by
  have pos : 0 < spacing x := Int.pow_pos (by decide)
  have := Int.mul_ediv_add_emod x (spacing x)
  have := Int.emod_nonneg x (Int.ne_of_gt pos)
  have := Int.emod_lt_of_pos x pos
  simp only [round, nearest]
  split <;> omega

def step (acc t : Int) := round (acc + round t)
def errorBudget (acc : Int) : List Int → Int
  | [] => 0
  | t::ts => spacing t + spacing (acc + round t) + errorBudget (step acc t) ts

/-- An absolute forward error certificate in half-units of 2^-298.
    No positivity or absence-of-cancellation condition on the products. -/
theorem forward (xs : List Int) (acc : Int) :
    let err := 2 * (xs.foldl step acc - xs.foldl (· + ·) acc);
    -errorBudget acc xs ≤ err ∧ err ≤ errorBudget acc xs := by
  induction xs generalizing acc with
  | nil => simp [errorBudget]
  | cons x xs ih =>
    have add (ys : List Int) (z : Int) : ys.foldl (· + ·) z = z + ys.foldl (· + ·) 0 := by
      induction ys generalizing z with
      | nil => simp
      | cons a rest h =>
        simp only [List.foldl_cons]
        rw [h (z+a), h (0+a)]
        omega
    have prev := ih (step acc x)
    simp only [List.foldl_cons, errorBudget]
    simp only at prev
    rw [add xs (acc+x)]
    rw [add xs (step acc x)] at prev
    have := halfUlp x
    have := halfUlp (acc + round x)
    unfold step at *
    omega

end CLean.Numeric.Float32
