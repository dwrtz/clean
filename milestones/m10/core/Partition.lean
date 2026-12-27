import Std

namespace FJ

-- The empty input is handled before division. A request of zero asks for
-- caller-only execution. There are never more lanes than input elements.
def width (n asked : Nat) : Nat := min n (max 1 asked)

theorem width_le (n asked : Nat) : width n asked ≤ n :=
  Nat.min_le_left _ _

theorem width_pos {n : Nat} (asked : Nat) (hn : 0 < n) : 0 < width n asked := by
  unfold width
  omega

-- The first n % w chunks receive one extra element each.
def cut (n w i : Nat) : Nat := i * (n / w) + min i (n % w)

@[simp] theorem cut_zero (n w : Nat) : cut n w 0 = 0 := by
  simp [cut]

theorem cut_end (n w : Nat) (hw : 0 < w) : cut n w w = n := by
  have rem := Nat.mod_lt n hw
  unfold cut
  rw [Nat.min_eq_right (Nat.le_of_lt rem)]
  exact Nat.div_add_mod n w

variable {n w s i j x : Nat}

theorem cut_step (n w i : Nat) :
    cut n w (i+1) = cut n w i + n / w + (if i < n % w then 1 else 0) := by
  unfold cut
  rw [Nat.succ_mul]
  split <;> omega

theorem cut_mono (n w : Nat) (ij : i ≤ j) : cut n w i ≤ cut n w j := by
  have := Nat.mul_le_mul_right (n / w) ij
  unfold cut
  omega

theorem cut_strict (wn : w ≤ n) (ij : i < j) (jw : j ≤ w) :
    cut n w i < cut n w j := by
  have := Nat.mul_lt_mul_of_pos_right ij (Nat.div_pos wn (by omega))
  unfold cut
  omega

theorem cut_le (hw : 0 < w) (iw : i ≤ w) : cut n w i ≤ n := by
  exact Nat.le_trans (cut_mono n w iw) (Nat.le_of_eq (cut_end n w hw))

-- No overflow in either the product or the subsequent sum of the C formula.
theorem cut_arithmetic (hw : 0 < w) (iw : i ≤ w) :
    i * (n / w) ≤ cut n w i ∧ cut n w i ≤ n :=
  ⟨Nat.le_add_right _ _, cut_le hw iw⟩

-- Only s threads actually started. The caller runs lane s and takes the
-- entire unassigned suffix, even when the first attempted spawn failed.
def start (n w j : Nat) : Nat := cut n w j
def stop (n w s j : Nat) : Nat := if j < s then cut n w (j+1) else n

@[simp] theorem stop_caller (n w s : Nat) : stop n w s s = n := by
  simp [stop]

theorem bounds (wn : w ≤ n) (sw : s < w) (js : j ≤ s) :
    start n w j < stop n w s j ∧ stop n w s j ≤ n := by
  have hw : 0 < w := by omega
  unfold start stop
  split
  · exact ⟨cut_strict wn (by omega) (by omega), cut_le hw (by omega)⟩
  · have h := cut_strict wn (by omega : j < w) (Nat.le_refl w)
    rw [cut_end n w hw] at h
    exact ⟨h, Nat.le_refl n⟩

theorem separated (wn : w ≤ n) (sw : s < w) (ij : i < j) (js : j ≤ s) :
    stop n w s i ≤ start n w j := by
  rw [stop, if_pos (by omega), start]
  by_cases adjacent : i+1 = j
  · simp only [adjacent, Nat.le_refl]
  · exact Nat.le_of_lt (cut_strict wn (by omega) (by omega))

def owns (n w s j x : Nat) : Prop :=
  j ≤ s ∧ start n w j ≤ x ∧ x < stop n w s j

theorem owner_unique (wn : w ≤ n) (sw : s < w)
    (left : owns n w s i x) (right : owns n w s j x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans (separated wn sw lt right.1) right.2.1) left.2.2)
  · exact eq
  · exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans (separated wn sw gt left.1) left.2.1) right.2.2)

private theorem owner_exists (w s : Nat) (xn : x < n) : ∃ j, owns n w s j x := by
  induction s with
  | zero => exact ⟨0,Nat.le_refl _, by simp [start], by simpa using xn⟩
  | succ s ih =>
    by_cases tail : start n w (s+1) ≤ x
    · exact ⟨s+1,Nat.le_refl _,tail, by simpa using xn⟩
    obtain ⟨j,le,lo,hi⟩ := ih
    refine ⟨j,by omega,lo,?_⟩
    rw [stop,if_pos (by omega)]
    by_cases eq : j = s
    · subst j
      exact Nat.lt_of_not_ge tail
    · rwa [stop,if_pos (by omega)] at hi

theorem coverage (wn : w ≤ n) (sw : s < w) (xn : x < n) :
    ∃ j, owns n w s j x ∧ ∀ i, owns n w s i x → i = j := by
  obtain ⟨j,owner⟩ := owner_exists w s xn
  exact ⟨j,owner,fun _ h => owner_unique wn sw h owner⟩

-- The caller's contribution is ready first. The parent adds one result
-- after each successful join, in increasing order of thread index.
def fold (v : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => v s
  | j+1 => fold v s j + v j

variable {P v : Nat → Nat}

theorem fold_prefix (base : P 0 = 0) (mono : ∀ i j, i ≤ j → P i ≤ P j)
    (each : ∀ j, j ≤ s → v j = P (stop n w s j) - P (start n w j))
    (js : j ≤ s) :
    fold v s j = P n - P (cut n w s) + P (cut n w j) := by
  induction j with
  | zero => simp [fold, each s (Nat.le_refl _), start, base]
  | succ j ih =>
    have before := mono _ _ (cut_mono n w (Nat.le_succ j))
    rw [fold, ih (by omega), each j (by omega), stop, if_pos (by omega), start]
    rw [Nat.add_assoc, Nat.add_sub_of_le before]

theorem reduction (wn : w ≤ n) (sw : s < w) (base : P 0 = 0)
    (mono : ∀ i j, i ≤ j → P i ≤ P j) (bound : ∀ i, P i ≤ i)
    (each : ∀ j, j ≤ s → v j = P (stop n w s j) - P (start n w j)) :
    fold v s s = P n ∧ ∀ j, j ≤ s → fold v s j ≤ n := by
  have last : P (cut n w s) ≤ P n :=
    mono _ _ (Nat.le_trans (Nat.le_of_lt (bounds wn sw (Nat.le_refl s)).1)
      (bounds wn sw (Nat.le_refl s)).2)
  constructor
  · rw [fold_prefix base mono each (Nat.le_refl s)]
    exact Nat.sub_add_cancel last
  · intro j js
    have previous := mono _ _ (cut_mono n w js)
    have := bound n
    rw [fold_prefix base mono each js]
    omega

end FJ
