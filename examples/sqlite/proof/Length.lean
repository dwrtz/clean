/- SQLite lengthFunc on a live TEXT byte span. An empty suffix denotes
   the mandatory trailing NUL. A zero inside the span stops either scan.
   No well-formedness hypothesis is imposed on the byte sequence. -/
namespace SQLite.Length

def high (b : UInt8) : Bool := decide (128 ≤ b)

def continuation (b : UInt8) : Bool := decide (128 ≤ b ∧ b < 192)

def contribution (prev : Bool) (b : UInt8) : Nat :=
  if b = 0 then 0 else if prev && continuation b then 0 else 1

def count (prev : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: bs => if b = 0 then 0 else contribution prev b + count (high b) bs

def carry (prev : Bool) : List UInt8 → Bool
  | [] => prev
  | b :: bs => if b = 0 then prev else carry (high b) bs

theorem append (prev : Bool) (xs ys : List UInt8) :
    count prev (xs ++ ys) =
      count prev xs + if 0 ∈ xs then 0 else count (carry prev xs) ys := by
  induction xs generalizing prev with
  | nil => simp [count, carry]
  | cons b bs ih =>
    by_cases h : b = 0
    · subst b
      simp [count]
    · simp [count, carry, h, Ne.symm h, ih, Nat.add_assoc]

theorem carry_append (prev : Bool) (xs ys : List UInt8) :
    carry prev (xs ++ ys) =
      if 0 ∈ xs then carry prev xs else carry (carry prev xs) ys := by
  induction xs generalizing prev with
  | nil => simp [carry]
  | cons b bs ih =>
    by_cases h : b = 0
    · subst b
      simp [carry]
    · simp [carry, h, Ne.symm h, ih]

theorem firstNul (prev : Bool) (xs ys : List UInt8) :
    count prev (xs ++ 0 :: ys) = count prev xs := by
  rw [append]
  simp [count]

theorem bound (prev : Bool) (xs : List UInt8) : count prev xs ≤ xs.length := by
  induction xs generalizing prev with
  | nil => simp [count]
  | cons b bs ih =>
    have tail := ih (high b)
    simp only [count, contribution, List.length_cons]
    repeat' split
    all_goals omega

def beforeNul (xs : List UInt8) : List UInt8 := xs.takeWhile (· != 0)

theorem truncate (prev : Bool) (xs : List UInt8) :
    count prev xs = count prev (beforeNul xs) := by
  unfold beforeNul
  induction xs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = 0
    · subst b
      simp [count]
    · simp [h, count, ← ih]

theorem beforeNul_noZero (xs : List UInt8) : 0 ∉ beforeNul xs := by
  unfold beforeNul
  induction xs with
  | nil => simp
  | cons b bs ih =>
    by_cases h : b = 0
    · subst b
      simp
    · simp [h, Ne.symm h, ih]

/-- Feed disjoint blocks in order. A block containing NUL contributes
    its own prefix count and prevents any subsequent block being used. -/
def pieces (prev : Bool) : List (List UInt8) → Nat
  | [] => 0
  | xs :: rest => count prev xs + if 0 ∈ xs then 0 else pieces (carry prev xs) rest

theorem chunks (prev : Bool) (xss : List (List UInt8)) :
    count prev xss.flatten = pieces prev xss := by
  induction xss generalizing prev with
  | nil => rfl
  | cons xs xss ih => simp [pieces, append, ih]

/-- In the C comparison, integer promotion followed by conversion to
    u8 has the same residue as UInt8 subtraction, including at zero. -/
def ascii (b : UInt8) : Bool := decide (b - 1 < 0x80 - 1)

def trail (b : UInt8) : Bool := decide (b &&& 0xc0 = 0x80)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem byteCases : ∀ i : Fin 256, let b := UInt8.ofNat i.val
    (ascii b = true ↔ b ≠ 0 ∧ high b = false) ∧
    trail b = continuation b ∧
    (trail b = true → b ≠ 0 ∧ high b = true) := by decide +kernel

theorem classify (b : UInt8) :
    (ascii b = true ↔ b ≠ 0 ∧ high b = false) ∧
    trail b = continuation b ∧
    (trail b = true → b ≠ 0 ∧ high b = true) := by
  simpa only [UInt8.ofNat_toNat] using byteCases ⟨b.toNat, b.toNat_lt⟩

/-- The inner loop can consume only high, nonzero bytes. On exit its
    first unconsumed byte is counted exactly as in the outer loop. -/
theorem skip (xs : List UInt8) :
    (beforeNul xs).length =
      (xs.takeWhile trail).length + (beforeNul (xs.dropWhile trail)).length ∧
    count true xs = count false (xs.dropWhile trail) := by
  induction xs with
  | nil => simp [count, beforeNul]
  | cons b bs ih =>
    rcases classify b with ⟨_,mask,kind⟩
    cases t : trail b with
    | false =>
      have cont := mask.symm.trans t
      simp [t, count, contribution, cont]
    | true =>
      obtain ⟨nonzero, hi⟩ := kind t
      have cont := mask.symm.trans t
      unfold beforeNul at *
      simp [t, nonzero, count,
        contribution, hi, cont, ih.1, ih.2, Nat.add_right_comm]

/-- Offsets of z and z0 relative to the original pointer. The outer
    step advances z alone. Each inner step advances both pointers. -/
structure Offsets where
  z : Nat
  z0 : Nat

def Offsets.step (rest : Offsets) (skipped : Nat) : Offsets :=
  ⟨1 + skipped + rest.z, skipped + rest.z0⟩

def scan (xs : List UInt8) : Offsets :=
  match xs with
  | [] => ⟨0, 0⟩
  | b :: bs =>
    if ascii b then (scan bs).step 0
    else if b = 0 then ⟨0, 0⟩
    else (scan (bs.dropWhile trail)).step (bs.takeWhile trail).length
termination_by xs.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.dropWhile_sublist trail).length_le

def upstream (xs : List UInt8) : Nat := (scan xs).z - (scan xs).z0

theorem offsets (xs : List UInt8) :
    (scan xs).z = (beforeNul xs).length ∧
    (scan xs).z0 + count false xs = (scan xs).z := by
  match xs with
  | [] => simp [scan, beforeNul, count]
  | b :: bs =>
    rw [scan]
    split
    · next asciiByte =>
      have ⟨nonzero, lo⟩ := (classify b).1.mp asciiByte
      have ⟨hz, hc⟩ := offsets bs
      unfold beforeNul at *
      simp only [Offsets.step, count, contribution, nonzero, lo, List.takeWhile_cons]
      simp [nonzero]
      omega
    · next notAscii =>
      split
      · next nul => subst b; simp [count, beforeNul]
      · next nonzero =>
        have hi : high b = true := by
          cases h : high b
          · exact False.elim (notAscii ((classify b).1.mpr ⟨nonzero, h⟩))
          · rfl
        have ⟨hz, hc⟩ := offsets (bs.dropWhile trail)
        have ⟨lengthEq, countEq⟩ := skip bs
        unfold beforeNul at *
        simp [Offsets.step, count, contribution, nonzero, hi]
        omega
termination_by xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.dropWhile_sublist trail).length_le
  · simp

theorem equivalent (xs : List UInt8) : upstream xs = count false xs := by
  unfold upstream
  have := (offsets xs).2
  omega

/-- At completion both pointers are within the span including its
    trailing NUL. Their subtraction represents a nonnegative length. -/
theorem pointerBounds (xs : List UInt8) :
    (scan xs).z0 ≤ (scan xs).z ∧ (scan xs).z ≤ xs.length := by
  have ⟨stop, diff⟩ := offsets xs
  have n : (beforeNul xs).length ≤ xs.length :=
    (List.takeWhile_sublist _).length_le
  omega

/-- The pointer z stands on the first zero, even if there are bytes
    after it. The final appended zero models SQLite's terminator. -/
theorem terminator (xs : List UInt8) :
    (xs ++ [0])[(scan xs).z]? = some 0 ∧
    ∀ i < (scan xs).z, ∃ b : UInt8, (xs ++ [0])[i]? = some b ∧ b ≠ 0 := by
  rw [(offsets xs).1]
  unfold beforeNul
  induction xs with
  | nil => simp
  | cons b bs ih =>
    by_cases h : b = 0
    · subst b
      simp
    · rw [List.takeWhile_cons, if_pos (by simp [h]), List.length_cons,
          List.cons_append, List.getElem?_cons_succ]
      refine ⟨ih.1, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨b, rfl, h⟩
      | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi)

/-- Under SQLite's signed byte-count bound, the cast to the 32-bit
    result type preserves the exact mathematical count. -/
theorem result (xs : List UInt8) (small : xs.length < 2^31) :
    (Int32.ofNat (upstream xs)).toInt = (count false xs : Int) := by
  rw [equivalent]
  exact Int32.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt (bound false xs) small)

theorem partition (blocks : List (List UInt8)) :
    upstream blocks.flatten = pieces false blocks :=
  (equivalent blocks.flatten).trans (chunks false blocks)

end SQLite.Length
