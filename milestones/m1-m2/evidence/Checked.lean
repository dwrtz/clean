import Std

/- A small x86-64 C17 expression model. Inputs are unsigned bytes, promoted to
   int without loss. All supported arithmetic takes place in signed int.
   eval uses unbounded integers. It is meaningful for C only together with Safe. -/
namespace Byte

inductive Expr where
  | a | b | localD
  | lit (n : Nat)
  | neg (x : Expr)
  | sub (x y : Expr)
  | add (x y : Expr)
  | lt (x y : Expr)
  | ge (x y : Expr)
  | gt (x y : Expr)
  | le (x y : Expr)
  | choose (c x y : Expr)

def fits (v : Int) : Prop := -2147483648 ≤ v ∧ v ≤ 2147483647

def eval (a b d : Int) : Expr → Int
  | .a => a
  | .b => b
  | .localD => d
  | .lit n => ↑n
  | .neg x => -eval a b d x
  | .sub x y => eval a b d x - eval a b d y
  | .add x y => eval a b d x + eval a b d y
  | .lt x y => if eval a b d x < eval a b d y then 1 else 0
  | .ge x y => if eval a b d x ≥ eval a b d y then 1 else 0
  | .gt x y => if eval a b d x > eval a b d y then 1 else 0
  | .le x y => if eval a b d x ≤ eval a b d y then 1 else 0
  | .choose c x y =>
    if eval a b d c = 0 then eval a b d y else eval a b d x

-- Every evaluated intermediate must fit, even if the final value would fit.
def safe (a b d : Int) : Expr → Prop
  | .a => fits a
  | .b => fits b
  | .localD => fits d
  | .lit n => fits (↑n)
  | .neg x => safe a b d x ∧ fits (-eval a b d x)
  | .sub x y => safe a b d x ∧ safe a b d y ∧ fits (eval a b d x - eval a b d y)
  | .add x y => safe a b d x ∧ safe a b d y ∧ fits (eval a b d x + eval a b d y)
  | .lt x y | .ge x y | .gt x y | .le x y => safe a b d x ∧ safe a b d y
  | .choose c x y =>
    safe a b d c ∧ (if eval a b d c = 0 then safe a b d y else safe a b d x)

structure Body where
  initial : Expr
  result : Expr

-- With no local declaration, the frontend uses an unreachable dummy slot initialized to 0.
def distance (body : Body) : Prop :=
  ∀ x y : Fin 256,
    let a : Int := x.val
    let b : Int := y.val
    let d := eval a b 0 body.initial
    safe a b 0 body.initial ∧ safe a b d body.result ∧
    eval a b d body.result = (↑(a - b).natAbs : Int)

end Byte


/-
  Read-only spans of length n. Functions on Nat stand for arbitrary extensions
  beyond the span. The checked interpreter cannot read those extensions.
  .none represents insufficient fuel, a failed bound or undefined arithmetic.
-/
namespace Sad
abbrev Bytes := Nat → Fin 256
def U32 : Nat := 4294967295
def U64 : Nat := 18446744073709551615

def delta (x y : Fin 256) : Nat := ((x.val : Int) - y.val).natAbs

theorem deltaBound (x y : Fin 256) : delta x y ≤ 255 := by
  have := x.isLt
  have := y.isLt
  unfold delta
  omega

def segment (a b : Bytes) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => segment a b i k + delta (a (i+k)) (b (i+k))

abbrev spec (a b : Bytes) (n : Nat) := segment a b 0 n

theorem segBound (a b : Bytes) (i n : Nat) :
    segment a b i n ≤ 255*n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment]
    have := deltaBound (a (i+n)) (b (i+n))
    omega

theorem segJoin (a b : Bytes) (i n k : Nat) :
    segment a b i n + segment a b (i+n) k = segment a b i (n+k) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment.eq_2, ← Nat.add_assoc, ih, Nat.add_succ, segment.eq_2]
    simp [Nat.add_assoc]

theorem specStep (a b : Bytes) (i : Nat) :
    spec a b (i+1) = spec a b i + delta (a i) (b i) := by
  simp [spec, segment]

theorem sumFits (a b : Bytes) (i : Nat) (h : i ≤ U32) : spec a b i ≤ U64 := by
  have := segBound a b 0 i
  unfold U32 at h
  unfold U64 spec
  omega

-- Four 64-bit lanes, in increasing memory order. Natural addition is used
-- only under the explicit no-wrap checks in the interpreter.
structure Quad where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat

def Quad.total (x : Quad) := x.q0 + x.q1 + x.q2 + x.q3
def Quad.add (x y : Quad) : Quad :=
  ⟨x.q0+y.q0, x.q1+y.q1, x.q2+y.q2, x.q3+y.q3⟩
def Quad.fits (x : Quad) : Prop :=
  x.q0 ≤ U64 ∧ x.q1 ≤ U64 ∧ x.q2 ≤ U64 ∧ x.q3 ≤ U64
instance (x : Quad) : Decidable x.fits := by unfold Quad.fits; infer_instance

theorem Quad.fits_of_total (x : Quad) (h : x.total ≤ U64) : x.fits := by
  unfold Quad.total at h
  unfold Quad.fits
  omega

structure Order where
  r0 : Fin 4
  r1 : Fin 4
  r2 : Fin 4
  r3 : Fin 4

def Quad.lane (x : Quad) (r : Fin 4) :=
  match r.val with
  | 0 => x.q0
  | 1 => x.q1
  | 2 => x.q2
  | _ => x.q3

def reduce (o : Order) (x : Quad) :=
  x.lane o.r0 + x.lane o.r1 + x.lane o.r2 + x.lane o.r3

-- The fixed pair of 32-byte copies and VPSADBW, under the Intel lane rule.
-- Lane l covers exactly bytes i + 8*l through i + 8*l + 7 inclusive.
def psad (a b : Bytes) (i : Nat) : Quad :=
  ⟨segment a b i 8, segment a b (i+8) 8, segment a b (i+16) 8, segment a b (i+24) 8⟩

theorem psadBound (a b : Bytes) (i : Nat) :
    let z := psad a b i
    z.q0 ≤ 2040 ∧ z.q1 ≤ 2040 ∧ z.q2 ≤ 2040 ∧ z.q3 ≤ 2040 := by
  exact ⟨segBound a b i 8, segBound a b (i+8) 8, segBound a b (i+16) 8, segBound a b (i+24) 8⟩

theorem psadTotal (a b : Bytes) (i : Nat) : (psad a b i).total = segment a b i 32 := by
  unfold Quad.total psad
  dsimp only
  rw [segJoin a b i 8 8, segJoin a b i 16 8, segJoin a b i 24 8]

theorem vectorStep (a b : Bytes) (i : Nat) (acc : Quad)
    (inv : acc.total = spec a b i) :
    (acc.add (psad a b i)).total = spec a b (i+32) := by
  have joint := segJoin a b 0 i 32
  rw [Nat.zero_add, ← psadTotal] at joint
  change spec a b i + (psad a b i).total = spec a b (i+32) at joint
  rw [← joint, ← inv]
  unfold Quad.total Quad.add
  dsimp only
  omega

structure VectorLoop where
  limit : Nat
  step : Nat
  order : Order

-- Optional 8-byte cleanup. Both temporary 128-bit inputs are initialized to zero.
-- Exactly the low 8 bytes are overwritten. PSADBW produces two 64-bit values,
-- of which the code copies only the low lane. This model uses the same per-lane
-- relation as the 32-byte step and requires only 8 readable bytes.
def low8 (a b : Bytes) (i : Nat) := segment a b i 8

structure Suffix where
  limit : Nat
  step : Nat

def SuffixOK (w : Suffix) : Prop := 8 ≤ w.limit ∧ w.step = 8

structure Kernel where
  byte : Byte.Body
  start : Nat
  scalarStep : Nat
  inclusive : Bool
  vec : Option VectorLoop
  suffix : Option Suffix

-- A schema for the admitted Clang statements. Every evaluated signed
-- expression, input span access, index update and 64-bit addition is checked.
def byteOK (f : Byte.Body) (x y : Fin 256) : Prop :=
  let a : Int := x.val
  let b : Int := y.val
  let d := Byte.eval a b 0 f.initial
  Byte.safe a b 0 f.initial ∧ Byte.safe a b d f.result ∧
  0 ≤ Byte.eval a b d f.result

def byteValue (f : Byte.Body) (x y : Fin 256) : Nat :=
  let a : Int := x.val
  let b : Int := y.val
  let d := Byte.eval a b 0 f.initial
  (Byte.eval a b d f.result).toNat

theorem byteSound (f : Byte.Body) (h : Byte.distance f) (x y : Fin 256) :
    byteOK f x y ∧ byteValue f x y = delta x y := by
  have z := h x y
  dsimp only at z
  unfold byteOK byteValue delta
  dsimp only
  rw [z.2.2]
  exact ⟨⟨z.1, z.2.1, by omega⟩, by omega⟩

open scoped Classical in
noncomputable def scalar (p : Kernel) (a b : Bytes) (n : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, i, s =>
    if (if p.inclusive then i ≤ n else i < n) then
      if i < n then
        if byteOK p.byte (a i) (b i) then
          let t := s + byteValue p.byte (a i) (b i)
          if t ≤ U64 ∧ i+p.scalarStep ≤ U32 then
            scalar p a b n fuel (i+p.scalarStep) t
          else none
        else none
      else none
    else some s

theorem scalarCorrect (p : Kernel) (a b : Bytes) (n : Nat)
    (hn : n ≤ U32) (hb : Byte.distance p.byte)
    (step : p.scalarStep = 1) (guard : p.inclusive = false)
    (fuel i s : Nat) (hi : i ≤ n) (hf : n-i < fuel) (inv : s = spec a b i) :
    scalar p a b n fuel i s = some (spec a b n) := by
  induction fuel generalizing i s with
  | zero => omega
  | succ fuel ih =>
    rw [scalar, guard]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : i < n
    · have facts := byteSound p.byte hb (a i) (b i)
      have sum : s + byteValue p.byte (a i) (b i) = spec a b (i+1) := by
        rw [inv, facts.2, specStep]
      have bound := sumFits a b (i+1) (by omega)
      have inc : i+1 ≤ U32 := by omega
      rw [if_pos h, if_pos h, if_pos facts.1]
      rw [step, sum, if_pos ⟨bound, inc⟩]
      exact ih (i+1) _ (by omega) (by omega) rfl
    · rw [if_neg h, inv, show i = n by omega]

noncomputable def cleanup (p : Kernel) (a b : Bytes) (n : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, i, s =>
    match p.suffix with
    | none => scalar p a b n (n+1) i s
    | some w =>
      if i ≤ n then
        if n-i ≥ w.limit then
          if i+8 ≤ n ∧ i+w.step ≤ U32 then
            let t := s + low8 a b i
            if t ≤ U64 then cleanup p a b n fuel (i+w.step) t else none
          else none
        else scalar p a b n (n+1) i s
      else none

theorem cleanupCorrect (p : Kernel) (a b : Bytes) (n : Nat)
    (hn : n ≤ U32) (hb : Byte.distance p.byte)
    (step : p.scalarStep = 1) (guard : p.inclusive = false)
    (hs : ∀ w, p.suffix = some w → SuffixOK w)
    (fuel i s : Nat) (hi : i ≤ n) (hf : n-i < fuel) (inv : s = spec a b i) :
    cleanup p a b n fuel i s = some (spec a b n) := by
  induction fuel generalizing i s with
  | zero => omega
  | succ fuel ih =>
    have tail := scalarCorrect p a b n hn hb step guard (n+1) i s hi (by omega) inv
    rw [cleanup]
    cases e : p.suffix with
    | none => exact tail
    | some w =>
      simp only [if_pos hi]
      have hw := hs w e
      rcases hw with ⟨width, stride⟩
      by_cases h : n-i ≥ w.limit
      · have room : i+8 ≤ n := by omega
        have joint := segJoin a b 0 i 8
        rw [Nat.zero_add] at joint
        have sum : s + low8 a b i = spec a b (i+8) := by
          rw [inv]
          exact joint
        have bound := sumFits a b (i+8) (by omega)
        rw [if_pos h, stride, if_pos (And.intro room (Nat.le_trans room hn)), sum, if_pos bound]
        exact ih (i+8) _ room (by omega) rfl
      · rw [if_neg h]
        exact tail

noncomputable def vector (p : Kernel) (v : VectorLoop) (a b : Bytes) (n : Nat) :
    Nat → Nat → Quad → Option Nat
  | 0, _, _ => none
  | fuel+1, i, acc =>
    if i ≤ n then
      if n-i ≥ v.limit then
        if i+32 ≤ n ∧ i+v.step ≤ U32 then
          let next := acc.add (psad a b i)
          if next.fits then vector p v a b n fuel (i+v.step) next
          else none
        else none
      else
        let s := reduce v.order acc
        -- Nonnegative summands. A bound on s bounds every left-associated prefix.
        if s ≤ U64 then cleanup p a b n (n+1) i s else none
    else none

def VectorOK (v : VectorLoop) : Prop :=
  32 ≤ v.limit ∧ v.step = 32 ∧ (∀ x : Quad, reduce v.order x = x.total)

theorem vectorCorrect (p : Kernel) (v : VectorLoop) (a b : Bytes) (n : Nat)
    (hn : n ≤ U32) (hb : Byte.distance p.byte)
    (step : p.scalarStep = 1) (guard : p.inclusive = false)
    (hs : ∀ w, p.suffix = some w → SuffixOK w)
    (hv : VectorOK v)
    (fuel i : Nat) (acc : Quad) (hi : i ≤ n) (hf : n-i < fuel) (inv : acc.total = spec a b i) :
    vector p v a b n fuel i acc = some (spec a b n) := by
  induction fuel generalizing i acc with
  | zero => omega
  | succ fuel ih =>
    rw [vector, if_pos hi]
    rcases hv with ⟨width, stride, reduction⟩
    by_cases h : n-i ≥ v.limit
    · have room : i + 32 ≤ n := by omega
      have sum := vectorStep a b i acc inv
      have fits := Quad.fits_of_total (acc.add (psad a b i))
        (sum ▸ sumFits a b (i+32) (by omega))
      rw [if_pos h, stride, if_pos (And.intro room (Nat.le_trans room hn)), if_pos fits]
      exact ih (i+32) _ room (by omega) sum
    · have bound := sumFits a b i (by omega)
      rw [if_neg h, reduction, inv, if_pos bound]
      exact cleanupCorrect p a b n hn hb step guard hs (n+1) i _ hi (by omega) rfl

noncomputable def run (p : Kernel) (a b : Bytes) (n : Nat) : Option Nat :=
  match p.vec with
  | none => cleanup p a b n (n+1) p.start 0
  | some v => vector p v a b n (n+1) p.start ⟨0,0,0,0⟩

-- One public contract for every candidate. Returning some requires that every
-- read, signed calculation and finite-width update check succeeded within fuel.
def exact_v1 (p : Kernel) : Prop :=
  ∀ a b : Bytes, ∀ n : Nat, n ≤ U32 → run p a b n = some (spec a b n)

theorem certify (p : Kernel) (hb : Byte.distance p.byte) (start : p.start = 0)
    (step : p.scalarStep = 1) (guard : p.inclusive = false)
    (hs : ∀ w, p.suffix = some w → SuffixOK w)
    (hv : ∀ v, p.vec = some v → VectorOK v) : exact_v1 p := by
  intro a b n hn
  unfold run
  cases e : p.vec with
  | none =>
    rw [start]
    exact cleanupCorrect p a b n hn hb step guard hs (n+1) 0 0 (by omega) (by omega) rfl
  | some v =>
    rw [start]
    exact vectorCorrect p v a b n hn hb step guard hs (hv v e) (n+1) 0 _ (by omega) (by omega) rfl

-- A true wrapping-addition guard at an index with only 31 bytes left.
theorem wrappingGuardWitness :
    let n := U32
    let i := 4294967264
    i % 32 = 0 ∧ i ≤ n ∧ (i+32) % (U32+1) ≤ n ∧ n-i = 31 := by decide

end Sad


namespace Sad

def scalarKernel : Kernel := ⟨⟨(.sub .a .b), (.choose (.lt .localD (.lit 0)) (.neg .localD) .localD)⟩, 0, 1, false, none, none⟩
def avx2Kernel : Kernel := ⟨⟨(.sub .a .b), (.choose (.lt .localD (.lit 0)) (.neg .localD) .localD)⟩, 0, 1, false, some ⟨32, 32, ⟨0, 1, 2, 3⟩⟩, some ⟨8, 8⟩⟩

theorem scalar_checked : exact_v1 scalarKernel := by
  apply certify
  · intro x y
    have hx := x.isLt
    have hy := y.isLt
    simp [scalarKernel, Byte.safe, Byte.eval, Byte.fits]
    all_goals (repeat' first | omega | split)
  · rfl
  · rfl
  · rfl
  · simp [scalarKernel]
  · simp [scalarKernel]

theorem avx2_checked : exact_v1 avx2Kernel := by
  apply certify
  · intro x y
    have hx := x.isLt
    have hy := y.isLt
    simp [avx2Kernel, Byte.safe, Byte.eval, Byte.fits]
    all_goals (repeat' first | omega | split)
  · rfl
  · rfl
  · rfl
  · simp [avx2Kernel, SuffixOK]
  · intro v eq
    simp [avx2Kernel] at eq
    subst v
    refine ⟨by decide, by decide, ?_⟩
    intro x
    simp [reduce, Quad.lane, Quad.total]
    all_goals omega

theorem same_result (a b : Bytes) (n : Nat) (hn : n ≤ U32) :
    run scalarKernel a b n = run avx2Kernel a b n := by
  rw [scalar_checked a b n hn, avx2_checked a b n hn]

#print axioms scalar_checked
#print axioms avx2_checked
#print axioms same_result
end Sad
