namespace Inc
open CL Project CM LF F_table_put

-- These computations execute even on overwrites, including when there is
-- no room to allocate a successor. The pointer subtraction in the mirror
-- test is within a single logical array and fits signed ptrdiff_t.
theorem arithmetic {c q : Nat} (cfg : Mode) (f : Form c q) :
    c+1 ≤ maxWord ∧ 4*q ≤ maxWord ∧
    q + initDiv cfg ≤ maxWord ∧ q + copyDiv cfg ≤ maxWord ∧
    0 < initDiv cfg ∧ 0 < copyDiv cfg ∧
    initSteps cfg q ≤ beginCopy cfg q ∧ copySteps cfg q ≤ 4*q ∧
    c < 2^63 := by
  unfold Form Epoch.limit maxWord at *
  cases cfg <;> simp only [beginCopy,initSteps,copySteps,initDiv,copyDiv] <;> omega

-- Each phase occupies the least possible number of successful fresh
-- insertions for its fixed budget. Separate phases cannot start later.
theorem minimal {q c : Nat} (cfg : Mode) (f : Form c q) (a b : Nat) :
    (nextSize c ≤ a * initStep cfg ↔ initSteps cfg q ≤ a) ∧
    (c ≤ b * copyStep cfg ↔ copySteps cfg q ≤ b) := by
  have large := (unit_exact f).2.2.2
  have cap := f.1
  cases cfg <;> simp only [initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] <;> omega

theorem latest {q c : Nat} (cfg : Mode) (f : Form c q) {s a b : Nat}
    (zeros : nextSize c ≤ a * initStep cfg) (copies : c ≤ b * copyStep cfg)
    (byDeadline : s + a + b ≤ 4*q) :
    s ≤ beginInit cfg q := by
  have init := (minimal cfg f a b).1.mp zeros
  have copy := (minimal cfg f a b).2.mp copies
  unfold beginInit beginCopy
  omega

-- Totals over all fresh keys in the cycle. The argument u counts the
-- pre-insertion states already processed, and includes the idle prefix.
def totals (cfg : Mode) (q c : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | u+1 =>
    let prev := totals cfg q c u
    (prev.1 + initWork cfg q u (nextSize c), prev.2 + scanWork cfg q u c)

theorem cumulative {q c : Nat} (cfg : Mode) (f : Form c q) (u : Nat) (le : u ≤ 4*q) :
    totals cfg q c u =
      (min (initStart cfg q u) (nextSize c), min (copyStart cfg q u) c) := by
  induction u with
  | zero => simp [totals,initStart,copyStart]
  | succ u ih =>
    have large := (unit_exact f).2.2.2
    have cap := f.1
    have win := windows cfg q f.2.1
    rw [totals,ih (by omega)]
    simp only [initWork,scanWork,initEnd,copyEnd,Prod.mk.injEq]
    constructor
    · split <;> cases cfg <;>
        simp only [initStart,initStep,beginInit,beginCopy,initSteps,copySteps,initDiv,copyDiv] at * <;> omega
    · split <;> cases cfg <;>
        simp only [copyStart,copyStep,beginCopy,copySteps,copyDiv] at * <;> omega

theorem work_exact {q c : Nat} (cfg : Mode) (f : Form c q) :
    totals cfg q c (2*q) = (0,0) ∧ totals cfg q c (4*q) = (nextSize c,c) := by
  have win := windows cfg q f.2.1
  have large := (unit_exact f).2.2.2
  have cap := f.1
  rw [cumulative cfg f _ (by omega),cumulative cfg f _ (by omega)]
  cases cfg <;> simp only [Prod.mk.injEq,initStart,copyStart,initStep,copyStep,
    beginInit,beginCopy,initSteps,copySteps,initDiv,copyDiv] at * <;> omega

-- A sample records a stable state *after* an insertion and before the
-- next fresh write. The publication step has already discharged the draft.
def exposure (cfg : Mode) (q : Nat) := 4*q - 1 - beginInit cfg q

theorem exposure_exact (cfg : Mode) {q : Nat} (lo : 2 ≤ q) :
    exposure cfg q + 1 = initSteps cfg q + copySteps cfg q := by
  have win := windows cfg q lo
  unfold exposure beginInit beginCopy at *
  omega

theorem ordering {q : Nat} (lo : 2 ≤ q) :
    2*q < beginInit .smooth q ∧ beginInit .smooth q ≤ beginInit .standard q ∧
    beginInit .standard q ≤ beginInit .fast q ∧
    exposure .fast q ≤ exposure .standard q ∧ exposure .standard q ≤ exposure .smooth q := by
  simp only [exposure,beginInit,beginCopy,initSteps,copySteps,initDiv,copyDiv]
  omega

theorem large_profiles (k : Nat) :
    beginInit .standard (4*k) = 13*k ∧ beginInit .fast (4*k) = 14*k ∧
    beginInit .smooth (4*k) = 12*k ∧ beginCopy .standard (4*k) = 14*k ∧
    beginCopy .fast (4*k) = 15*k ∧ beginCopy .smooth (4*k) = 14*k ∧
    exposure .standard (4*k) = 3*k-1 ∧ exposure .fast (4*k) = 2*k-1 ∧
    exposure .smooth (4*k) = 4*k-1 := by
  simp only [exposure,beginInit,beginCopy,initSteps,copySteps,initDiv,copyDiv]
  omega

variable {cfg : Mode} {o : Obj} {d : Draft} {k v : Nat}

theorem bytes_exact (valid : Valid cfg o d) (other : List Nat) :
    Epoch.bytes (privateCaps ⟨o,d⟩ ++ other) = Epoch.bytes other +
      if beginInit cfg (unitSize o.f_cap) < o.f_used then 24+16*nextSize o.f_cap else 0 := by
  rw [private_exact valid]
  simp only [reserved]
  split <;> simp [Epoch.bytes,Epoch.cost,Nat.add_comm]

theorem grant_irrelevant (k v : Nat) (present : o.f_cap ≠ 0)
    (safe : o.f_used ≠ beginInit cfg (unitSize o.f_cap) ∨
      o.f_keys.buf.data (locate o.f_keys.buf k) ≠ 0) :
    put cfg o d k v false = put cfg o d k v true := by
  rcases safe with h | h <;> simp [put,present,h]

theorem denial (h : Valid cfg o d) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (nz : k ≠ 0) (present : o.f_cap ≠ 0)
    (fresh : o.f_keys.buf.data (locate o.f_keys.buf k) = 0)
    (atStart : o.f_used = beginInit cfg (unitSize o.f_cap)) :
    put cfg o d k v false = (false,⟨o,d⟩) ∧ Refines cfg o d k v (put cfg o d k v false) := by
  exact ⟨by simp [put,nz,present,fresh,atStart],put_refines h kw vw false⟩

end Inc
