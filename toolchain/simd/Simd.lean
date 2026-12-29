import Init

/- Source-level semantics for packed byte predicates. Lanes and bit numbers
   both start at zero. Outside the live span the byte function is arbitrary. -/
namespace CLean.Simd

abbrev Bytes := Nat → UInt8
abbrev Lanes := Nat → Bool

def load (p : Bytes) (base lane : Nat) := p (base + lane)

def pack : Nat → Lanes → Nat
  | 0, _ => 0
  | n+1, f => (f 0).toNat + 2 * pack n (fun j => f (j+1))

theorem bit (n : Nat) (f : Lanes) (i : Nat) :
    (pack n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    cases i with
    | zero => cases h : f 0 <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, show ((f 0).toNat + 2 * pack n (fun j => f (j+1))) / 2 =
        pack n (fun j => f (j+1)) by have := (f 0).toNat_le; omega, ih]
      simp

theorem bound (n : Nat) (f : Lanes) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    have := (f 0).toNat_le
    have := ih (fun j => f (j+1))
    omega

theorem packAnd (n : Nat) (a b : Lanes) :
    pack n a &&& pack n b = pack n (fun j => a j && b j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, bit, bit, bit]
  by_cases h : i < n <;> simp [h]

/-- Cast to unsigned before widening. A shift of at least 64 is undefined
    and must be ruled out separately at every call site. -/
def join (lo hi shift : Nat) := lo ||| ((hi <<< shift) % 2^64)

theorem halves (f g : Lanes) :
    join (pack 32 f) (pack 32 g) 32 =
      pack 64 (fun i => if i < 32 then f i else g (i-32)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [join, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, bit, bit, bit]
  by_cases a : i < 32
  · simp [a, show ¬ i ≥ 32 by omega, show i < 64 by omega]
  · by_cases b : i < 64
    · simp [a, b, show i ≥ 32 by omega, show i-32 < 32 by omega]
    · simp [a, b]

def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x % 2 + ones (x / 2) n

/-- The subborrow intrinsic uses an untruncated comparison and a
    truncated difference. In particular the all-ones subtrahend is legal. -/
def subborrow (incoming : Bool) (a b : Nat) :=
  (UInt64.ofNat (a + 2^64 - (b + incoming.toNat)), decide (a < b + incoming.toNat))

def popclear (nl : Nat) (diff : UInt64) :=
  ones (UInt64.ofNat nl &&& ~~~diff).toNat 64

end CLean.Simd
