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

theorem windows (cfg : Mode) (q : Nat) (h : 2 ≤ q) :
    2*q ≤ beginInit cfg q ∧ beginInit cfg q < beginCopy cfg q ∧ beginCopy cfg q < 4*q := by
  cases cfg <;> simp only [beginInit,beginCopy,initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] <;> omega

variable {cfg : Mode}

theorem setup {c q u : Nat} (h : Form c q) (fits : c ≤ maxOld)
    (a : beginInit cfg q ≤ u) (b : u < beginCopy cfg q) :
    let n := nextSize c
    initStart cfg q u < initEnd cfg q u n ∧ initEnd cfg q u n ≤ n ∧
    initEnd cfg q u n - initStart cfg q u ≤ initStep cfg ∧
    initStart cfg q u + initStep cfg ≤ maxWord ∧
    (u+1 < beginCopy cfg q → initEnd cfg q u n = initStart cfg q (u+1)) ∧
    (u+1 = beginCopy cfg q → initEnd cfg q u n = n) ∧ (u = beginInit cfg q → initStart cfg q u = 0) := by
  have big := (unit_exact h).2.2.2
  have size := (Epoch.allocation c).2.mp fits
  cases cfg <;> simp only [initEnd,initStart,beginInit,beginCopy,initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] at * <;> omega

theorem slice {c q u : Nat} (h : Form c q) (a : beginCopy cfg q ≤ u) (b : u < 4*q) :
    copyStart cfg q u < copyEnd cfg q u c ∧ copyEnd cfg q u c ≤ c ∧
    copyEnd cfg q u c - copyStart cfg q u ≤ copyStep cfg ∧ copyStart cfg q u + copyStep cfg ≤ maxWord ∧
    (u+1 < 4*q → copyEnd cfg q u c = copyStart cfg q (u+1)) ∧
    (u+1 = 4*q → copyEnd cfg q u c = c ∧ copyEnd cfg q u c - copyStart cfg q u < copyStep cfg) ∧
    (u = beginCopy cfg q → copyStart cfg q u = 0) := by
  unfold Form Epoch.limit at h
  cases cfg <;> simp only [copyStart,copyEnd,beginInit,beginCopy,initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] at * <;> omega

theorem deadline (cfg : Mode) {q c : Nat} (h : Form c q) :
    beginCopy cfg q - beginInit cfg q = initSteps cfg q ∧ 4*q - beginCopy cfg q = copySteps cfg q ∧
    initEnd cfg q (beginCopy cfg q-1) (nextSize c) = nextSize c ∧
    copyEnd cfg q (4*q-1) c = c ∧ 4*q = 2 * unitSize (nextSize c) := by
  have big := (unit_exact h).2.2.2
  unfold Form at h
  cases cfg <;> simp only [unitSize,initEnd,copyEnd,initStart,copyStart,beginInit,beginCopy,initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] at * <;> omega

-- Bounds count initialization or source visits and destination searches.
-- A single linear-probe search may still traverse a collision cluster.
def initWork (cfg : Mode) (q u n : Nat) :=
  if beginInit cfg q ≤ u ∧ u < beginCopy cfg q then initEnd cfg q u n - initStart cfg q u else 0
def scanWork (cfg : Mode) (q u c : Nat) :=
  if beginCopy cfg q ≤ u then copyEnd cfg q u c - copyStart cfg q u else 0

theorem budget (cfg : Mode) (q u c n : Nat) :
    initWork cfg q u n ≤ initStep cfg ∧ scanWork cfg q u c ≤ copyStep cfg ∧
    (initWork cfg q u n = 0 ∨ scanWork cfg q u c = 0) ∧ scanWork cfg q u c + 1 ≤ copyStep cfg + 1 := by
  unfold initWork scanWork initEnd copyEnd
  split <;> split <;> omega

end Inc
