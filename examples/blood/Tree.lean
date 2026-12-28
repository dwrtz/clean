import Init

namespace CLean.Tree

/-- A zero in a lane's unsigned minimum exactly captures whether any
    input byte to that lane was NUL. 255 is a safe initial value. -/
theorem zeroLane (bytes : List UInt8) (acc : UInt8) :
    bytes.foldl min acc = 0 ↔ acc = 0 ∨ 0 ∈ bytes := by
  induction bytes generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.mem_cons]
    have h : min acc x = 0 ↔ acc = 0 ∨ x = 0 := by
      change (if acc ≤ x then acc else x) = 0 ↔ _
      split <;> simp only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at * <;> omega
    rw [h]
    simp [or_assoc, eq_comm]

theorem zeroBlock (bytes : List UInt8) :
    bytes.foldl min 255 = 0 ↔ 0 ∈ bytes := by
  simp [zeroLane]

/-- Both 32-byte loads and both shifted loads stay in bounds. -/
theorem block (n pos width lane : Nat) (wide : 0 < width) (valid : width ≤ n)
    (live : pos + 64 ≤ n - width + 1) (localLane : lane < 64) :
    pos + lane < n ∧ pos + lane + (width - 1) < n ∧ pos + 64 ≤ n := by omega

/-- Every byte of each 32-byte newline probe is in the live gap. -/
theorem lines (pos n probe lane : Nat) (live : pos + 128 ≤ n)
    (index : probe < 4) (byte : lane < 32) :
    pos + 32 * probe + lane < n := by omega

/-- Moving the incomplete suffix leaves room for another read and keeps
    the source and destination wholly inside the worker's allocation. -/
theorem refill (used cut capacity lane : Nat) (full : used = capacity)
    (positive : 0 < cut) (valid : cut ≤ used) (live : lane < used - cut) :
    used - cut < capacity ∧ lane < capacity ∧ cut + lane < capacity := by omega

/-- Model a file as complete lines. Each line contributes at most one row. -/
def numbered {α : Type} (hit : α → Bool) : Nat → List α → List (Nat × α)
  | _, [] => []
  | row, x :: xs =>
    let rest := numbered hit (row+1) xs
    if hit x then (row,x) :: rest else rest

/-- At any complete-line boundary, carrying the next line number gives
    the same ordered output as scanning the file in one pass. -/
theorem resume {α : Type} (hit : α → Bool) (row : Nat) (xs ys : List α) :
    numbered hit row (xs ++ ys) =
      numbered hit row xs ++ numbered hit (row + xs.length) ys := by
  induction xs generalizing row with
  | nil => simp [numbered]
  | cons x xs ih =>
    have step : row + (xs.length + 1) = row + 1 + xs.length := by omega
    cases h : hit x <;> simp [numbered, h, ih, step]

/-- A span records at most one candidate mask per 64 legal starts.
    This also reserves space for the final partially filled block. -/
theorem capacity (starts full : Nat) (bounded : starts ≤ 128*64)
    (live : full*64 < starts) : full < 128 := by omega

/-- Masked tail loads touch only the live lanes of each probe. -/
theorem partialBlock (pos width starts n lane : Nat) (wide : 0 < width)
    (span : pos + starts + width ≤ n+1) (valid : lane < starts) :
    pos + lane < n ∧ pos + lane + (width-1) < n := by omega

/-- A probe stores the row number at its block boundary. Counting
    only LF bytes strictly before the selected lane gives its row. -/
theorem rank (before blockPrefix : List UInt8) (line : Nat) :
    line + (before ++ blockPrefix).count 10 =
      (line + before.count 10) + blockPrefix.count 10 := by
  rw [List.count_append, Nat.add_assoc]

end CLean.Tree
