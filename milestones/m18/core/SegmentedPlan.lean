namespace Inc
open Project CL LF

-- q is the only scale in the schedule. C stores neither a second cursor
-- nor an independently updated phase flag. A failed reserve or overwrite
-- cannot change the cursor.
def Form (c q : Nat) : Prop := c + 1 = 8*q ∧ 2 ≤ q ∧ c ≤ Epoch.limit

theorem unit_exact {c q : Nat} (h : Form c q) :
    unitSize c = q ∧ c/2 = 4*q-1 ∧ 0 < c ∧ nextSize c + 1 = 16*q := by
  unfold Form at h
  unfold unitSize nextSize
  split <;> omega

theorem double {c q : Nat} (h : Form c q) (fits : c ≤ maxOld) :
    Form (nextSize c) (2*q) ∧ nextSize c ≤ maxWord/8 := by
  have big := (unit_exact h).2.2.2
  have size := (Epoch.allocation c).2.mp fits
  unfold Form Epoch.limit at *
  omega

theorem windows (q : Nat) (h : 2 ≤ q) :
    2*q ≤ beginInit q ∧ beginInit q < beginCopy q ∧ beginCopy q < 4*q := by
  unfold beginInit beginCopy span
  omega

theorem setup {c q u : Nat} (h : Form c q) (fits : c ≤ maxOld)
    (a : beginInit q ≤ u) (b : u < beginCopy q) :
    let n := nextSize c
    initStart q u < initEnd q u n ∧ initEnd q u n ≤ n ∧
    initEnd q u n - initStart q u ≤ 64 ∧
    initStart q u + 64 ≤ maxWord ∧
    (u+1 < beginCopy q → initEnd q u n = initStart q (u+1)) ∧
    (u+1 = beginCopy q → initEnd q u n = n) ∧ (u = beginInit q → initStart q u = 0) := by
  have big := (unit_exact h).2.2.2
  have size := (Epoch.allocation c).2.mp fits
  simp only [initEnd,initStart,beginInit,beginCopy,span] at *
  omega

theorem slice {c q u : Nat} (h : Form c q) (a : beginCopy q ≤ u) (b : u < 4*q) :
    copyStart q u < copyEnd q u c ∧ copyEnd q u c ≤ c ∧
    copyEnd q u c - copyStart q u ≤ 32 ∧ copyStart q u + 32 ≤ maxWord ∧
    (u+1 < 4*q → copyEnd q u c = copyStart q (u+1)) ∧
    (u+1 = 4*q → copyEnd q u c = c ∧ copyEnd q u c - copyStart q u ≤ 31) ∧
    (u = beginCopy q → copyStart q u = 0) := by
  unfold Form Epoch.limit at h
  simp only [copyStart,copyEnd,beginCopy,span] at *
  omega

theorem deadline {q c : Nat} (h : Form c q) :
    beginCopy q - beginInit q = span q ∧ 4*q - beginCopy q = span q ∧
    initEnd q (beginCopy q-1) (nextSize c) = nextSize c ∧
    copyEnd q (4*q-1) c = c ∧ 4*q = 2 * unitSize (nextSize c) := by
  have big := (unit_exact h).2.2.2
  unfold Form at h
  simp only [unitSize,initEnd,copyEnd,initStart,copyStart,beginInit,beginCopy,span] at *
  omega

-- Bounds count initialization or source visits and destination searches.
-- A single linear-probe search may still traverse a collision cluster.
def initWork (q u n : Nat) :=
  if beginInit q ≤ u ∧ u < beginCopy q then initEnd q u n - initStart q u else 0
def scanWork (q u c : Nat) :=
  if beginCopy q ≤ u then copyEnd q u c - copyStart q u else 0

theorem budget (q u c n : Nat) :
    initWork q u n ≤ 64 ∧ scanWork q u c ≤ 32 ∧
    (initWork q u n = 0 ∨ scanWork q u c = 0) ∧ scanWork q u c + 1 ≤ 33 := by
  unfold initWork scanWork initEnd copyEnd
  split <;> split <;> omega

end Inc
