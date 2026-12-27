namespace Epoch
open CM Project CL LF

-- Layout of this provider. The old 16-byte header leaves the same maximum
-- whole cell count as the 24-byte header on this particular 64-bit ABI.
theorem layout {n : Nat} (width : WidthOK n) :
    0 < 16512 + 128*n ∧ 16512 + 128*n ≤ maxWord ∧ (16512 + 128*n) % 64 = 0 ∧
    (∀ j < 256, 128 + j*64 + 64 ≤ 16512) ∧
    (∀ i < n, 16512 + i*128 + 128 ≤ 16512 + 128*n) := by
  have hi := width.2.1
  unfold maxWord
  refine ⟨by omega,by omega,?_,fun j hj => by omega,fun i hi => by omega⟩
  rw [Nat.add_mod,Nat.mul_mod]; simp

def limit := (maxWord - 24) / 16
theorem allocation (cap : Nat) :
    ((limit - 1) / 2 = maxOld) ∧ (cap ≤ maxOld ↔ 24 + 16 * nextSize cap ≤ maxWord) := by
  refine ⟨by decide,?_⟩
  unfold maxOld maxWord nextSize
  split <;> omega

variable {n : Nat} (w : World n)

-- Logical publication events and later clock bumps need not coincide.
-- The first publication from a null root does not retire anything.
def publications (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if w.cap i t = w.cap i (t+1) then publications i t else publications i t + 1

theorem size_step (i t : Nat) :
    w.cap i (t+1) = w.cap i t ∨
    (w.cap i (t+1) = nextSize (w.cap i t) ∧ w.cap i t ≤ maxOld) := by
  unfold World.cap
  generalize h : w.tables t = b
  generalize g : w.tables (t+1) = c
  have tick := w.step t
  rw [h,g] at tick
  generalize w.op t = action at tick
  cases tick with
  | idle => exact .inl rfl
  | @write k v ok grant obj valid pub =>
    by_cases eq : i = k%n
    · subst i
      simp only [CM.set,if_true]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact .inl rfl
      | grow _ _ small _ _ size => exact .inr ⟨size,small⟩
    · simp [CM.set,eq]

theorem capacity (i t : Nat) :
    (publications w i t = 0 ∧ w.cap i t = 0 ∨
     0 < publications w i t ∧ w.cap i t + 1 = 8 * 2 ^ publications w i t) ∧
    w.cap i t ≤ limit := by
  induction t with
  | zero =>
    have z : w.cap i 0 = 0 := by rw [World.cap,w.init]; rfl
    exact ⟨.inl ⟨rfl,z⟩,by omega⟩
  | succ t ih =>
    rw [publications]
    rcases size_step w i t with same|⟨size,small⟩
    · rw [same,if_pos rfl]; exact ih
    have bound := (allocation _).2.mp small
    have ne : w.cap i t ≠ w.cap i (t+1) := by unfold nextSize at size; split at size <;> omega
    rw [if_neg ne,size]
    refine ⟨.inr ⟨by omega,?_⟩,by unfold limit; omega⟩
    rcases ih.1 with ⟨z,empty⟩|⟨nz,val⟩
    · rw [z,empty]; decide
    · have pos : 0 < w.cap i t := by
        have h := Nat.two_pow_pos (publications w i t)
        omega
      rw [nextSize, if_neg (Nat.ne_of_gt pos),Nat.pow_succ]; omega

theorem bounded (i t : Nat) : publications w i t ≤ 56 := by
  obtain ⟨cases_,hi⟩ := capacity w i t
  rcases cases_ with z|⟨_,eq⟩
  · omega
  apply Nat.le_of_not_gt
  intro big
  have h : 2^57 ≤ 2^(publications w i t) :=
    Nat.pow_le_pow_right (by decide) big
  unfold limit maxWord at hi
  omega

-- Count each shard's fetch_add events in the SC prefix. A completed
-- increment consumes a distinct noninitial publication on that shard.
structure Meter (w : World n) where
  count : Nat → Nat → Nat
  ordered : ∀ i a b, a ≤ b → count i a ≤ count i b
  charged : ∀ i t, count i t ≤ publications w i t - 1

variable {w} (m : Meter w)

def ticks (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => ticks t j + m.count j t

def clock (t : Nat) := 1 + ticks m t n

theorem tick_bounds (t u j : Nat) (le : t ≤ u) :
    ticks m t j ≤ ticks m u j ∧ ticks m u j ≤ 55*j := by
  induction j with
  | zero => simp [ticks]
  | succ j ih =>
    rw [ticks,ticks]
    have h := m.ordered j t u le
    have g := m.charged j u
    have b := bounded w j u
    omega

theorem no_wrap (width : WidthOK n) {t u : Nat} (le : t ≤ u) :
    0 < clock m t ∧ clock m t ≤ clock m u ∧ clock m u ≤ 14081 ∧ clock m u < maxWord := by
  have hi := width.2.1
  have b := tick_bounds m t u n le
  unfold clock maxWord
  omega

end Epoch
