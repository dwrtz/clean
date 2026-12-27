macro "word_cases" : tactic =>
  `(tactic| (repeat' split
             all_goals
               simp only [ne_eq, not_true_eq_false, false_iff, true_iff, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
                 UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat,
                 UInt64.toNat_sub, UInt64.toNat_add] at *
               omega))

-- Contracts are reviewed independently of the generated definitions.
-- Every input is a 64-bit word, including bytes promoted by the scanner.
theorem cl_space_spec (c : UInt64) :
    cl_space c ≠ 0 ↔ c = 32 ∨ 9 ≤ c ∧ c ≤ 13 := by
  unfold cl_space
  word_cases

theorem cl_digit_spec (c : UInt64) :
    cl_digit c ≠ 0 ↔ 48 ≤ c ∧ c ≤ 57 := by
  have := c.toNat_lt
  unfold cl_digit
  word_cases

theorem cl_letter_spec (c : UInt64) :
    cl_letter c ≠ 0 ↔ c = 95 ∨ 97 ≤ c ∧ c ≤ 122 := by
  have := c.toNat_lt
  unfold cl_letter
  word_cases

theorem cl_fits_spec (n d : UInt64) (hd : d.toNat < 10) :
    cl_fits n d ≠ 0 ↔ 10*n.toNat + d.toNat < 2^64 := by
  unfold cl_fits
  word_cases

theorem cl_push_spec (n d : UInt64) (hd : d.toNat < 10) (h : cl_fits n d ≠ 0) :
    (cl_push n d).toNat = 10*n.toNat + d.toNat := by
  have hlt := (cl_fits_spec n d hd).mp h
  simp only [cl_push, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat]
  omega

private theorem cl_op_eq (c d : UInt64) :
    cl_op c d = if d ≠ 61 then c else
      if c = 33 ∨ c = 60 ∨ c = 61 ∨ c = 62 then c + 256 else 0 := by
  by_cases hd : d = 61
  · subst d
    by_cases h60 : c = 60
    · subst c; decide
    by_cases h62 : c = 62
    · subst c; decide
    by_cases h61 : c = 61
    · subst c; decide
    by_cases h33 : c = 33
    · subst c; decide
    simp [cl_op, *]
  · simp [cl_op, hd]

-- A promoted source byte produces an operator strictly below the literal
-- tag (512). Narrowing to the record's UInt16 field loses no information.
theorem cl_op_spec (c d : UInt64) :
    cl_op c d = (if d ≠ 61 then c else
      if c = 33 ∨ c = 60 ∨ c = 61 ∨ c = 62 then c + 256 else 0) ∧
    (c.toNat < 256 → (cl_op c d).toNat < 512 ∧ (cl_op c d).toUInt16.toUInt64 = cl_op c d) := by
  refine ⟨cl_op_eq c d, ?_⟩
  intro small
  have bound : (cl_op c d).toNat < 512 := by
    rw [cl_op_eq]
    split
    · omega
    split
    · rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      omega
    · decide
  refine ⟨bound, ?_⟩
  rw [← UInt64.toNat_inj]
  simp
  omega

theorem cl_prec_spec (x : UInt64) :
    cl_prec x =
      (if x = 42 then 7 else if x = 43 ∨ x = 45 then 6
       else if x = 60 ∨ x = 62 ∨ x = 316 ∨ x = 318 then 5
       else if x = 289 ∨ x = 317 then 4 else if x = 38 then 3
       else if x = 94 then 2 else if x = 124 then 1 else 0) := by
  by_cases h124 : x = 124
  · subst x; decide
  by_cases h94 : x = 94
  · subst x; decide
  by_cases h38 : x = 38
  · subst x; decide
  by_cases h317 : x = 317
  · subst x; decide
  by_cases h289 : x = 289
  · subst x; decide
  by_cases h60 : x = 60
  · subst x; decide
  by_cases h62 : x = 62
  · subst x; decide
  by_cases h316 : x = 316
  · subst x; decide
  by_cases h318 : x = 318
  · subst x; decide
  by_cases h43 : x = 43
  · subst x; decide
  by_cases h45 : x = 45
  · subst x; decide
  by_cases h42 : x = 42
  · subst x; decide
  simp [cl_prec, *]

theorem cl_room_spec (used extra capacity : UInt64) :
    cl_room used extra capacity ≠ 0 ↔ used.toNat + extra.toNat ≤ capacity.toNat := by
  have := used.toNat_lt
  have hcap := capacity.toNat_lt
  unfold cl_room
  word_cases

private theorem fuel_decreases (budget : UInt64) :
    (cl_fuel budget).toNat = budget.toNat - 1 ∧
    (budget ≠ 0 → (cl_fuel budget).toNat < budget.toNat) := by
  have := budget.toNat_lt
  unfold cl_fuel
  word_cases

-- The actual C budget function supplies exactly the recursive call's
-- predecessor, for arbitrary input sizes, branch choices and bodies.
theorem cl_fuel_spec (budget : UInt64) :
    (cl_fuel budget).toNat = budget.toNat - 1 ∧
    (budget ≠ 0 → (cl_fuel budget).toNat < budget.toNat) ∧
    ∀ o size body pos, CLean.Progress.run o size body budget.toNat .call pos =
      if budget = 0 then none
      else CLean.Progress.run o size body (cl_fuel budget).toNat body pos := by
  obtain ⟨eq, smaller⟩ := fuel_decreases budget
  refine ⟨eq, smaller, ?_⟩
  intro o size body pos
  rw [eq]
  split
  next zero => subst budget; exact CLean.Progress.call_zero
  next nonzero =>
    cases h : budget.toNat with
    | zero => exact (nonzero (UInt64.toNat_inj.mp h)).elim
    | succ k => exact CLean.Progress.run_call

-- Link the native precedence-climbing decision to the grammar. A zero
-- result stops the loop. A nonzero result is the strict right-hand floor.
theorem cl_bind_spec (o : CLean.Op) (floor : UInt64) :
    cl_bind 0 floor = 0 ∧ cl_bind (cl_prec (UInt64.ofNat o.code)) floor =
      (if floor ≤ UInt64.ofNat o.level then UInt64.ofNat (o.level + 1) else 0) := by
  cases o <;> simp [CLean.Op.code, CLean.Op.level, cl_bind, cl_prec] <;> split <;> simp_all

theorem cl_test_spec (o : CLean.Op) :
    cl_test (cl_prec (UInt64.ofNat o.code)) = (if o.test then 1 else 0) := by
  cases o <;> rfl

-- The C emitter takes the low octet first. Check the actual UTF-8 bytes,
-- including Lean's comparisons and three-character bitwise operators.
private def octets (n : UInt64) : List UInt8 :=
  if n < 256 then [n.toUInt8]
  else if n < 65536 then [n.toUInt8, (n >>> 8).toUInt8]
  else [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8]

theorem cl_spelling_spec (o : CLean.Op) (t : CLean.Target) :
    let n := cl_spelling (UInt64.ofNat o.code) (if t = .c then 0 else 1)
    0 < n ∧ n < 2^24 ∧ octets n = (o.symbol t).toList.flatMap String.utf8EncodeChar := by
  cases o <;> cases t <;> exact ⟨by decide, by decide, rfl⟩
