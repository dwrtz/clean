import Length
import Tail

/-!
A lane is one byte. Lane zero contributes bit zero to a movemask. The two
intrinsic specifications here are bit packing in address order and counting
the set bits of an unsigned 64-bit word. The inter-lane shifts, OR and AND
use Lean's fixed-width UInt64 operations, including truncation at bit 64.
-/
namespace SQLite.Masks
open SQLite.Length

def sign (b : UInt8) : Bool := (b >>> 7) == 1
def cont (b : UInt8) : Bool := (b &&& 0xc0) == 0x80

theorem highBit : sign = high := by
  have all : ∀ i : Fin 256, sign (UInt8.ofFin i) = high (UInt8.ofFin i) := by decide +kernel
  exact funext fun b => all b.toFin

theorem continuationBit : cont = continuation := by
  have all : ∀ i : Fin 256, cont (UInt8.ofFin i) = continuation (UInt8.ofFin i) := by decide +kernel
  exact funext fun b => all b.toFin

def pack (p : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | b :: bs => (p b).toNat + 2 * pack p bs

def movemask (p : UInt8 → Bool) (xs : List UInt8) : UInt64 :=
  UInt64.ofNat (pack p xs)

def skipMask (prev : Bool) (xs : List UInt8) : UInt64 :=
  Tail.cl_skip (movemask sign xs) (movemask cont xs) (UInt64.ofNat prev.toNat)

def carryWord (xs : List UInt8) : UInt64 :=
  movemask sign xs >>> UInt64.ofNat (xs.length - 1)

/-- Count the lowest n bits, one at a time. -/
def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x % 2 + ones (x / 2) n

def popcount (word : UInt64) := ones word.toNat 64

/-- Returning none transfers control to the scalar loop at this block's
    start, with neither the accumulated count nor the previous bit changed. -/
def block (prev : Bool) (xs : List UInt8) : Option (Nat × UInt64) :=
  if movemask (· == 0) xs = 0 then
    some (xs.length - popcount (skipMask prev xs), carryWord xs)
  else none

theorem packBound (p : UInt8 → Bool) (xs : List UInt8) : pack p xs < 2^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons b bs ih =>
    rw [List.length_cons, Nat.pow_succ, pack]
    have := (p b).toNat_le
    omega

theorem maskExact (p : UInt8 → Bool) (xs : List UInt8) (fits : xs.length ≤ 64) :
    (movemask p xs).toNat = pack p xs := by
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (packBound p xs)
    (Nat.pow_le_pow_right (by decide) fits))

theorem bounds (prev : Bool) (xs : List UInt8) (fits : xs.length ≤ 64) :
    (∀ p, (movemask p xs).toNat < 2^xs.length) ∧
    (skipMask prev xs).toNat < 2^xs.length := by
  have bound : ∀ p, (movemask p xs).toNat < 2^xs.length := fun p => by
    rw [maskExact p xs fits]
    exact packBound p xs
  refine ⟨bound,?_⟩
  rw [skipMask, Tail.cl_skip_spec, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (bound cont)

private theorem packZero (xs : List UInt8) : pack (· == 0) xs = 0 ↔ 0 ∉ xs := by
  induction xs with
  | nil => simp [pack]
  | cons b bs ih =>
    simp [pack, Nat.mul_eq_zero, ih, eq_comm (a := b) (b := 0)]

theorem zeroMask (xs : List UInt8) (fits : xs.length ≤ 64) :
    movemask (· == 0) xs = 0 ↔ 0 ∉ xs := by
  rw [← UInt64.toNat_inj, UInt64.toNat_zero, maskExact _ xs fits, packZero]

theorem hasNul (xs : List UInt8) (fits : xs.length ≤ 64) :
    movemask (· == 0) xs ≠ 0 ↔ 0 ∈ xs := by
  simp [zeroMask xs fits]

private theorem headBit (b : Bool) (n : Nat) : (b.toNat + 2*n).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [Nat.add_mod]

private theorem moreBits (b : Bool) (n i : Nat) :
    (b.toNat + 2*n).testBit (i+1) = n.testBit i := by
  rw [Nat.testBit_succ, show (b.toNat + 2*n) / 2 = n by have := b.toNat_le; omega]

/-- The scalar reference packed as one bit per suppressed continuation.
    This definition is independent of the fixed-width mask expression. -/
def suppressed (prev : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: bs => (prev && continuation b).toNat + 2 * suppressed (high b) bs

private theorem lanes (prev : Bool) (xs : List UInt8) (i : Nat) :
    (suppressed prev xs).testBit i =
      ((pack continuation xs).testBit i &&
       if i = 0 then prev else (pack high xs).testBit (i-1)) := by
  induction xs generalizing prev i with
  | nil => simp [suppressed, pack]
  | cons b bs ih =>
    cases i with
    | zero => simp only [suppressed, pack, headBit, if_true, Bool.and_comm]
    | succ i =>
      rw [suppressed, pack, pack, moreBits, moreBits, ih]
      cases i <;> simp only [Nat.succ_sub_one, Nat.succ_ne_zero, if_false, if_true, headBit, moreBits]

/-- In a full 64-byte block the last high bit is discarded by the left
    shift. No lane reads the discarded bit. The carry uses the unshifted mask. -/
theorem skipExact (prev : Bool) (xs : List UInt8) (fits : xs.length ≤ 64) :
    (skipMask prev xs).toNat = suppressed prev xs := by
  rw [skipMask, Tail.cl_skip_spec, highBit, continuationBit, UInt64.toNat_and, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt64.toNat_one, maskExact _ _ fits, maskExact _ _ fits,
    UInt64.toNat_ofNat_of_lt' (show prev.toNat < UInt64.size by
      have := prev.toNat_le; change _ < 2^64; omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lanes, Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, show 1 % 64 = 1 by decide]
  by_cases live : i < 64
  · cases i with
    | zero => cases prev <;> simp
    | succ i =>
      have small : prev.toNat.testBit (i+1) = false := by
        rw [Nat.testBit_succ, show prev.toNat / 2 = 0 by have := prev.toNat_le; omega]
        simp
      simp [small, live]
  · have gone : (pack continuation xs).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBound _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [gone]

private theorem onesZero (n : Nat) : ones 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ones, ih]

private theorem onesCons (b : Bool) (x n : Nat) :
    ones (b.toNat + 2*x) (n+1) = b.toNat + ones x n := by
  have := b.toNat_le
  rw [ones, show (b.toNat + 2*x) / 2 = x by omega,
    show (b.toNat + 2*x) % 2 = b.toNat by omega]

private theorem partition (prev : Bool) (xs : List UInt8) (depth : Nat)
    (fits : xs.length ≤ depth) (clean : 0 ∉ xs) :
    ones (suppressed prev xs) depth + count prev xs = xs.length := by
  induction xs generalizing prev depth with
  | nil => simp [suppressed, onesZero, count]
  | cons b bs ih =>
    simp only [List.length_cons] at fits
    simp only [List.mem_cons, not_or] at clean
    cases depth with
    | zero => omega
    | succ d =>
      have tail := ih (high b) d (by omega) clean.2
      have nz := Ne.symm clean.1
      rw [suppressed, onesCons, count, if_neg nz, contribution, if_neg nz, List.length_cons]
      cases prev && continuation b <;> simp only [Bool.toNat_true, Bool.toNat_false, if_true,
        Bool.false_eq_true, if_false] <;> omega

/-- Every lane either increments the count or sets one skip bit. In
    particular, subtracting the popcount cannot underflow. -/
theorem increment (prev : Bool) (xs : List UInt8) (fits : xs.length ≤ 64)
    (clean : 0 ∉ xs) :
    popcount (skipMask prev xs) ≤ xs.length ∧
    xs.length - popcount (skipMask prev xs) = count prev xs ∧
    count prev xs ≤ xs.length := by
  have split := partition prev xs 64 fits clean
  rw [popcount, skipExact prev xs fits]
  omega

/-- Same subtraction performed on unsigned machine words. -/
theorem subtract (prev : Bool) (xs : List UInt8) (fits : xs.length ≤ 64)
    (clean : 0 ∉ xs) :
    (UInt64.ofNat xs.length - UInt64.ofNat (popcount (skipMask prev xs))).toNat =
      count prev xs := by
  obtain ⟨le,eq,_⟩ := increment prev xs fits clean
  have width : (UInt64.ofNat xs.length).toNat = xs.length :=
    UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
  have bits : (UInt64.ofNat (popcount (skipMask prev xs))).toNat = popcount (skipMask prev xs) :=
    UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
  have safe := UInt64.le_iff_toNat_le.mpr (show
      (UInt64.ofNat (popcount (skipMask prev xs))).toNat ≤ (UInt64.ofNat xs.length).toNat by
    rw [width,bits]; exact le)
  rw [UInt64.toNat_sub_of_le _ _ safe, width, bits, eq]

private theorem top (prev : Bool) (xs : List UInt8) (positive : 0 < xs.length)
    (clean : 0 ∉ xs) :
    pack high xs >>> (xs.length - 1) = (carry prev xs).toNat := by
  induction xs generalizing prev with
  | nil => simp at positive
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at clean
    rw [pack, carry, if_neg (Ne.symm clean.1), List.length_cons, Nat.add_sub_cancel]
    cases bs with
    | nil => simp [pack, carry]
    | cons c cs =>
      have tail := ih (high b) (by simp) clean.2
      rw [List.length_cons, Nat.add_sub_cancel] at tail
      rw [List.length_cons, Nat.add_comm cs.length 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 1,
        Nat.pow_one, show ((high b).toNat + 2 * pack high (c :: cs)) / 2 = pack high (c :: cs) by
          have := (high b).toNat_le; omega]
      exact tail

/-- The right shift is strictly smaller than the word width, including
    the 64-byte case. Its result is exactly a single bit. -/
theorem carryOut (prev : Bool) (xs : List UInt8) (positive : 0 < xs.length)
    (fits : xs.length ≤ 64) (clean : 0 ∉ xs) :
    carryWord xs = UInt64.ofNat (carry prev xs).toNat := by
  apply UInt64.toNat_inj.mp
  have := (carry prev xs).toNat_le
  have width : xs.length - 1 < 64 := by omega
  rw [carryWord, highBit, UInt64.toNat_shiftRight, maskExact _ _ fits,
    UInt64.toNat_ofNat_of_lt' (show xs.length - 1 < UInt64.size by change _ < 2^64; omega),
    Nat.mod_eq_of_lt width, top prev xs positive clean,
    UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]

theorem correct (prev : Bool) (xs : List UInt8) (positive : 0 < xs.length)
    (fits : xs.length ≤ 64) :
    block prev xs = if 0 ∈ xs then none
      else some (count prev xs, UInt64.ofNat (carry prev xs).toNat) := by
  simp only [block, zeroMask xs fits]
  by_cases h : 0 ∈ xs
  · simp [h]
  · rw [if_pos h, if_neg h, (increment prev xs fits h).2.1, carryOut prev xs positive fits h]

/-- Consume the entire block on success. On seeing a NUL, the scalar
    scanner resumes at this block's first byte, with its original carry. -/
theorem append (prev : Bool) (xs ys : List UInt8) (positive : 0 < xs.length)
    (fits : xs.length ≤ 64) :
    (match block prev xs with
     | none => count prev (xs ++ ys)
     | some (n,bit) => n + count (bit == 1) ys) = count prev (xs ++ ys) := by
  rw [correct prev xs positive fits]
  by_cases clean : 0 ∈ xs
  · rw [if_pos clean]
  · rw [if_neg clean]
    rw [Length.append, if_neg clean]
    cases carry prev xs <;> rfl

/-- The block list can mix widths. A failed zero test falls back on
    the entire unread suffix. The scalar tail can have any length. -/
def stream (prev : Bool) : List (List UInt8) → List UInt8 → Nat
  | [], tail => count prev tail
  | xs :: rest, tail =>
    match block prev xs with
    | none => count prev (xs ++ (rest.flatten ++ tail))
    | some (n,bit) => n + stream (bit == 1) rest tail

theorem streamCount (prev : Bool) (blocks : List (List UInt8)) (tail : List UInt8)
    (widths : ∀ xs ∈ blocks, 0 < xs.length ∧ xs.length ≤ 64) :
    stream prev blocks tail = count prev (blocks.flatten ++ tail) := by
  induction blocks generalizing prev with
  | nil => rfl
  | cons xs rest ih =>
    have ⟨positive,fits⟩ := widths xs List.mem_cons_self
    have next := fun bit => ih bit fun ys h => widths ys (List.mem_cons_of_mem _ h)
    rw [stream, List.flatten_cons, List.append_assoc]
    have step := append prev xs (rest.flatten ++ tail) positive fits
    cases ok : block prev xs with
    | none => rfl
    | some result =>
      rw [ok] at step
      simpa only [next] using step

/-- A full scan, including its tail, returns SQLite's pointer difference.
    No UTF-8 validity or alignment of character boundaries is required. -/
theorem streamCorrect (blocks : List (List UInt8)) (tail : List UInt8)
    (widths : ∀ xs ∈ blocks, 0 < xs.length ∧ xs.length ≤ 64) :
    stream false blocks tail = upstream (blocks.flatten ++ tail) := by
  rw [streamCount false _ _ widths, equivalent]

end SQLite.Masks
