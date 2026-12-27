namespace LF
open CM Project CL

-- A cut counts shared commit steps. Each step is either a single writer
-- publication or a stutter. There is no bound on writer steps between
-- two successive loads by a reader.
structure World (n : Nat) where
  tables : Nat → Tables
  op : Nat → Option (Op × Reply)
  init : tables 0 = fun _ => Obj.empty
  step : ∀ j, Tick n (tables j) (op j) (tables (j+1))

namespace World
variable {n : Nat} (w : World n)

def state (t : Nat) := contents n (w.tables t)

theorem sound (t i : Nat) : Good (w.tables t i) := by
  induction t generalizing i with
  | zero => rw [w.init]; exact empty_good
  | succ t ih => exact ((tick_sound ih (w.step t)).1 i).1

theorem advances (i : Nat) {t u : Nat} (le : t ≤ u) :
    Advance (w.tables t i) (w.tables u i) := by
  induction le with
  | refl => exact stationary _
  | @step u _ ih =>
    exact advance_trans ih (((tick_sound (w.sound u) (w.step u)).1 i).2)

def cap (i t : Nat) := (w.tables t i).f_cap

-- A reader captured shard i's root at cut start. For each subsequent
-- observation, use the active state up to the first replacement, then
-- retain the final state of that generation forever. Capacity distinguishes
-- generations because growth is strict and no live root ever shrinks.
def stamp (i start : Nat) : Nat → Nat
  | 0 => start
  | d+1 => if w.cap i (start+d+1) = w.cap i start then start+d+1 else stamp i start d

theorem stamp_range (i start d : Nat) :
    start ≤ w.stamp i start d ∧ w.stamp i start d ≤ start+d ∧
    w.cap i (w.stamp i start d) = w.cap i start := by
  induction d with
  | zero => simp [stamp]
  | succ d ih =>
    rw [stamp]
    split
    · rename_i same
      exact ⟨by omega,by omega,same⟩
    · exact ⟨ih.1,by omega,ih.2.2⟩

theorem stamp_mono (i start : Nat) {d e : Nat} (h : d ≤ e) :
    w.stamp i start d ≤ w.stamp i start e := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step e _ ih =>
    have hi := (w.stamp_range i start e).2.1
    rw [stamp]
    split <;> omega

theorem retired_frozen (i start d : Nat) (larger : w.cap i start < w.cap i (start+d+1))
    {e : Nat} (after : d ≤ e) : w.stamp i start e = w.stamp i start d := by
  induction after with
  | refl => rfl
  | @step e le ih =>
    have h : w.cap i (start+d+1) ≤ w.cap i (start+e+1) :=
      (w.advances i (Nat.succ_le_succ (Nat.add_le_add_left le start))).larger
    rw [stamp,if_neg (by omega),ih]

theorem last_active (i start d : Nat) :
    w.stamp i start d = start+d ∨
    w.cap i start < w.cap i (w.stamp i start d + 1) := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [stamp]
    split
    · exact .inl rfl
    · rename_i different
      right
      rcases ih with eq|larger
      · have h : w.cap i start ≤ w.cap i (start+d+1) :=
          (w.advances i (by omega : start ≤ start+d+1)).larger
        rw [eq]; omega
      · exact larger

-- offsets are the numbers of intervening steps at each actual load.
-- Repeating the last offset pads an arbitrary finite observation.
def samples (i start : Nat) (offset : Nat → Nat) (j : Nat) :=
  w.tables (w.stamp i start (offset j)) i

def OrderedLoads (offset : Nat → Nat) : Prop := ∀ i j, i ≤ j → offset i ≤ offset j

theorem frames (i start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    Frames (w.samples i start offset) (w.cap i start) := by
  refine ⟨fun _ => w.sound _ _,fun j => (w.stamp_range i start (offset j)).2.2,?_⟩
  intro t u le pos bound nz
  have m := w.advances i (w.stamp_mono i start (ordered t u le))
  have left := (w.stamp_range i start (offset t)).2.2
  have right := (w.stamp_range i start (offset u)).2.2
  exact m.kept (right.trans left.symm) pos (Nat.lt_of_lt_of_eq bound left.symm) nz

def read (k old start : Nat) (offset : Nat → Nat) :=
  probe (w.samples (k%n) start offset) (w.cap (k%n) start) k old

theorem bounded_read (k old start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.read k old start offset = some (d,r) ∧ d ≤ w.cap (k%n) start := by
  obtain ⟨d,r,run,bound,_⟩ := probe_total (w.frames (k%n) start ordered) k old
  exact ⟨d,r,run,bound⟩

theorem read_point {k old start d : Nat} {r : Reply} {offset : Nat → Nat}
    (ordered : OrderedLoads offset) (run : w.read k old start offset = some (d,r)) :
    let cut := w.stamp (k%n) start (offset d)
    start ≤ cut ∧ cut ≤ start + offset d ∧ d ≤ w.cap (k%n) start ∧
    Spec (w.state cut) (.get k old) r (w.state cut) := by
  have bounds := w.stamp_range (k%n) start (offset d)
  obtain ⟨steps,answer⟩ := probe_sound (w.frames (k%n) start ordered) run
  refine ⟨bounds.1,bounds.2.1,steps,?_⟩
  generalize eq : view (w.samples (k%n) start offset d) = z at answer
  cases answer with
  | hit found => exact .hit ((congrFun eq k).trans found)
  | miss absent => exact .miss ((congrFun eq k).trans absent)

end World
end LF
