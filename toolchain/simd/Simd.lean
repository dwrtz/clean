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

/- A NEON comparison produces 0xff or 0. AND with the positional
   weights, then horizontally sum each group of eight bytes. -/
def weighted (f : Lanes) : Nat → Nat
  | 0 => 0
  | n+1 => weighted f n + (if f n then 2^n else 0)

theorem splitPack (f : Lanes) (a b : Nat) :
    pack (a+b) f = pack a f + 2^a * pack b (fun j => f (a+j)) := by
  induction a generalizing f with
  | zero => simp [pack]
  | succ a ih =>
    rw [Nat.succ_add, pack, pack, ih, Nat.pow_succ, Nat.mul_add]
    simp only [Nat.succ_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2^a)]
    rfl

theorem horizontal (f : Lanes) (n : Nat) : weighted f n = pack n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weighted, ih, splitPack f n 1]
    simp [pack]; cases f n <;> simp

theorem noSaturation (f : Lanes) : weighted f 8 < 256 := by
  rw [horizontal]
  exact bound 8 f

def bits16 (f : Lanes) := weighted f 8 + 256 * weighted (fun i => f (8+i)) 8
def neonMask (f : Lanes) := bits16 f + 65536 * bits16 (fun i => f (16+i))

theorem bitsExact (f : Lanes) : bits16 f = pack 16 f := by
  rw [bits16,horizontal,horizontal,splitPack f 8 8]

theorem neonExact (f : Lanes) : neonMask f = pack 32 f := by
  rw [neonMask,bitsExact,bitsExact,splitPack f 16 16]

def armSub (p : Bool) (a b : Nat) :=
  (UInt64.ofNat a - UInt64.ofNat b - UInt64.ofNat p.toNat,
   decide (a < b) || (decide (a = b) && p))

theorem armExact (p : Bool) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    armSub p a b = subborrow p a b := by
  unfold armSub subborrow
  congr 1
  · rw [← UInt64.toNat_inj, UInt64.toNat_sub, UInt64.toNat_sub]
    cases p <;> simp only [UInt64.toNat_ofNat', Bool.toNat_false, Bool.toNat_true] <;> omega
  · apply Bool.eq_iff_iff.mpr; cases p <;> simp <;> omega

end CLean.Simd
