
/-!
# No underrun or overrun after priming

CLean appends this section after the extracted AsyncC guards. A trace
describes *offered* packets and *requested* blocks, independent of whether
the queue would admit them. Count only arrivals after the initial fill.
A stale observation hides frames released or published since that start.
-/
namespace Buffer
open Async48 AsyncC

structure State where
  arrived : Nat
  played : Nat
  cursor : Cursor

def start : State := ⟨0, 0, ⟨0, 0⟩⟩

inductive Event where
  | push (packet hidden : Nat)
  | pull (block : Block) (hidden : Nat)

def next (x : State) : Event → State
  | .push n _ => {x with arrived := x.arrived + n}
  | .pull b _ => {x with played := x.played + b.outputs, cursor := advance x.cursor b}

/-- Every callback boundary, including prefixes that would follow a
    rejected event. The schedule itself never flushes or drops a frame. -/
def Every (p : State → Event → Prop) : State → List Event → Prop
  | _, [] => True
  | x, e :: es => p x e ∧ Every p (next x e) es

def Valid (x : State) : Event → Prop
  | .push n u => 0 < n ∧ u ≤ x.cursor.frames
  | .pull b u => 0 < b.outputs ∧ b.outputs ≤ 4096 ∧ unit ≤ b.step ∧
                 b.step ≤ upper ∧ u ≤ x.arrived

def Safe (initial cap : Nat) (x : State) : Prop :=
  x.cursor.rem < unit ∧ x.cursor.frames ≤ initial + x.arrived ∧
    initial + x.arrived ≤ cap + x.cursor.frames

/-- Demand and supply are *cumulative*. Count the new packet on a push
    and the full new demand on a pull, including observation lag. -/
def Fits (initial cap : Nat) (x : State) : Event → Prop
  | .push n u => initial + x.arrived + n + u ≤ cap + x.cursor.frames
  | .pull b u => (advance x.cursor b).frames + u ≤ initial + x.arrived

/-- `base` is the unbounded read cursor at the start of this run.
    The comparisons themselves use the extracted unsigned C operations. -/
def Passes (base initial cap : Nat) (x : State) : Event → Prop
  | .push n u =>
    ¬ cOverflow (.ofNat n) (.ofNat cap) (.ofNat (base + initial + x.arrived))
      (.ofNat (base + (x.cursor.frames - u)))
  | .pull b u =>
    let rd := UInt32.ofNat (base + x.cursor.frames)
    let avail := UInt32.ofNat (base + initial + (x.arrived - u)) - rd
    let need := needed x.cursor.rem b.step b.outputs
    ¬ cReject need avail ∧
    ∀ parts : List Nat, parts.sum = b.outputs →
      renders b.step parts x.cursor.rem avail.toNat rd (rd + need)
        (residue x.cursor.rem b.step b.outputs)

/-- Acceptance of both guards and every tile, even across UInt32 wraps. -/
theorem admit {initial cap : Nat} {x : State} {e : Event}
    (hc : cap ≤ 1048576) (safe : Safe initial cap x)
    (valid : Valid x e) (fits : Fits initial cap x e) (base : Nat) :
    Passes base initial cap x e ∧ Safe initial cap (next x e) := by
  obtain ⟨hr, hread, hwrite⟩ := safe
  cases e with
  | push n u =>
    change 0 < n ∧ u ≤ x.cursor.frames at valid
    unfold Fits at fits
    constructor
    · unfold Passes
      apply (push_admission (by omega) hc (by omega) (by omega)).mpr
      omega
    · simp only [Safe, next]
      omega
  | pull b u =>
    obtain ⟨_, hm, lo, hi, hu⟩ := valid
    simp only [Fits, advance] at fits
    have dist := u32_distance (w := base + initial + (x.arrived - u))
      (r := base + x.cursor.frames) (by omega) (by unfold scale; omega)
    let rd := UInt32.ofNat (base+x.cursor.frames)
    let avail := UInt32.ofNat (base+initial+(x.arrived-u)) - rd
    have ok : ¬ cReject (needed x.cursor.rem b.step b.outputs) avail := by
      apply (admission hr lo hi hm _).2.mpr
      unfold avail rd
      rw [dist]
      omega
    constructor
    · refine ⟨ok, ?_⟩
      intro parts eq
      have total := pull hr lo hi parts (by omega) avail rd
      rw [eq] at total
      exact total ok
    · simp only [Safe, next, advance]
      exact ⟨(division _ _ _).2, by omega, by omega⟩

def FaultFree (base initial cap : Nat) (x : State) (es : List Event) : Prop :=
  Every (Passes base initial cap) x es ∧ Safe initial cap (es.foldl next x)

theorem exact_budget {initial cap : Nat} (hc : cap ≤ 1048576) (base : Nat)
    {x : State} {es : List Event} (safe : Safe initial cap x)
    (valid : Every Valid x es) (fits : Every (Fits initial cap) x es) :
    FaultFree base initial cap x es := by
  induction es generalizing x with
  | nil => exact ⟨trivial, safe⟩
  | cons e es ih =>
    obtain ⟨v, vs⟩ := valid
    obtain ⟨f, fs⟩ := fits
    obtain ⟨passes, safe'⟩ := admit hc safe v f base
    obtain ⟨rest, final⟩ := ih safe' vs fs
    exact ⟨⟨passes, rest⟩, final⟩


/-- Two clocks, in input frames. `lag` bounds late capture at pulls.
    `lead` bounds early capture including each new packet. Both budgets
    include cursor visibility delays. `error` bounds accumulated rate
    correction, not the instantaneous error of an oscillator in ppm. -/
structure Limits where
  rate : Nat
  maxPull : Nat
  lag : Nat
  lead : Nat
  error : Nat

def refFrames (l : Limits) (p : Nat) := (p*l.rate)/unit

def Arrival (l : Limits) (x : State) : Event → Prop
  | .push n u => x.arrived + n + u ≤ refFrames l x.played + l.lead
  | .pull b u => b.outputs ≤ l.maxPull ∧
                 refFrames l x.played + u ≤ x.arrived + l.lag

def Tracking (l : Limits) (x : State) : Prop :=
  x.cursor.frames ≤ refFrames l x.played + l.error ∧
  refFrames l x.played ≤ x.cursor.frames + l.error

def Sized (l : Limits) (initial cap : Nat) : Prop :=
  l.lag + l.error + (l.maxPull*l.rate + unit-1)/unit ≤ initial ∧
  initial + l.lead + l.error ≤ cap

/-- No assumption of a constant ratio or a constant callback length. -/
theorem sufficient {l : Limits} {initial cap : Nat} {x : State} {e : Event}
    (size : Sized l initial cap) (a : Arrival l x e)
    (before : Tracking l x) (after : Tracking l (next x e)) :
    Fits initial cap x e := by
  cases e with
  | push =>
    simp only [Sized, Arrival, Tracking, Fits] at *
    omega
  | pull b u =>
    have block := Nat.mul_le_mul_right l.rate a.1
    simp only [Sized, Arrival, Tracking, Fits, next, refFrames, Nat.add_mul, unit, scale] at *
    omega

private theorem all_fit {l : Limits} {initial cap : Nat}
    (size : Sized l initial cap) (es : List Event) (x : State)
    (before : Tracking l x) (arrivals : Every (Arrival l) x es)
    (steps : Every (fun y e => Tracking l (next y e)) x es) :
    Every (Fits initial cap) x es := by
  induction es generalizing x with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨a, as'⟩ := arrivals
    obtain ⟨t, ts⟩ := steps
    exact ⟨sufficient size a before t, ih _ t as' ts⟩

/-- For an unbounded stream apply this to each finite prefix. -/
theorem no_faults {l : Limits} {initial cap : Nat} (hc : cap ≤ 1048576)
    (size : Sized l initial cap) (base : Nat) (es : List Event)
    (valid : Every Valid start es) (arrivals : Every (Arrival l) start es)
    (steps : Every (fun y e => Tracking l (next y e)) start es) :
    FaultFree base initial cap start es := by
  have t : Tracking l start := by simp [Tracking, start, refFrames]
  have h : Safe initial cap start := by
    simp [Safe, start, constants.2.1]
    unfold Sized at size
    omega
  exact exact_budget hc base h valid (all_fit size es start t arrivals steps)

/-- An independently checkable alternative to assuming Tracking.
    Each step differs from rate by at most delta integer ticks.
    The horizon counts output frames, including the current block. -/
def Bounded (rate horizon delta : Nat) (x : State) : Event → Prop
  | .push _ _ => True
  | .pull b _ => x.played + b.outputs ≤ horizon ∧
       b.step ≤ rate + delta ∧ rate ≤ b.step + delta

def Drift (rate delta : Nat) (x : State) : Prop :=
  time x.cursor ≤ x.played*rate + x.played*delta ∧
  x.played*rate ≤ time x.cursor + x.played*delta

theorem drift_step {rate horizon delta : Nat} {x : State} {e : Event}
    (h : Drift rate delta x) (bound : Bounded rate horizon delta x e) :
    Drift rate delta (next x e) := by
  cases e with
  | push => exact h
  | pull b u =>
    obtain ⟨_, plus, minus⟩ := bound
    have hi := Nat.mul_le_mul_left b.outputs plus
    have lo := Nat.mul_le_mul_left b.outputs minus
    simp only [Nat.mul_add] at hi lo
    simp only [Drift, next, Nat.add_mul, (advance_time x.cursor b).1] at *
    omega

theorem drift_frames {l : Limits} {horizon delta : Nat} {x : State}
    (h : Drift l.rate delta x) (p : x.played ≤ horizon) (r : x.cursor.rem < unit)
    (limit : horizon*delta ≤ l.error*unit) : Tracking l x := by
  have budget := Nat.le_trans (Nat.mul_le_mul_right delta p) limit
  unfold Drift time unit scale at h
  unfold unit scale at r budget
  unfold Tracking refFrames unit scale
  omega

private theorem all_track {l : Limits} {horizon delta : Nat}
    (limit : horizon*delta ≤ l.error*unit) (es : List Event) (x : State)
    (p : x.played ≤ horizon) (r : x.cursor.rem < unit)
    (d : Drift l.rate delta x) (steps : Every (Bounded l.rate horizon delta) x es) :
    Every (fun y e => Tracking l (next y e)) x es := by
  induction es generalizing x with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨b, bs⟩ := steps
    have d' := drift_step d b
    have p' : (next x e).played ≤ horizon := by
      cases e with
      | push => exact p
      | pull => exact b.1
    have r' : (next x e).cursor.rem < unit := by
      cases e with
      | push => exact r
      | pull block => exact (advance_time x.cursor block).2
    exact ⟨drift_frames d' p' r' limit, ih _ p' r' d' bs⟩

theorem horizon_safe {l : Limits} {horizon delta initial cap : Nat}
    (hc : cap ≤ 1048576) (size : Sized l initial cap)
    (limit : horizon*delta ≤ l.error*unit) (base : Nat) (es : List Event)
    (valid : Every Valid start es) (arrivals : Every (Arrival l) start es)
    (steps : Every (Bounded l.rate horizon delta) start es) :
    FaultFree base initial cap start es := by
  apply no_faults hc size base es valid arrivals
  exact all_track limit es start (Nat.zero_le _) constants.2.1
    (by simp [Drift, start, time]) steps

/-- One second, 32-frame maximum request, five 32-frame packets at startup.
    Round the ±1000 ppm step displacement up to a whole tick. -/
theorem one_second (base : Nat) (es : List Event)
    (valid : Every Valid start es)
    (arrivals : Every (Arrival ⟨nominal,32,64,47,49⟩) start es)
    (steps : Every (Bounded nominal 44100 ((nominal + 999)/1000)) start es) :
    FaultFree base 160 256 start es := by
  exact horizon_safe (l := ⟨nominal,32,64,47,49⟩) (by decide)
    (by unfold Sized; decide) (by decide) base es valid arrivals steps


/-- Peaks of the two signed excursions, clipped to zero. These give
    the exact range of feasible initial fills for a fixed demand trace. -/
def deficit (x : State) : Event → Nat
  | .push .. => 0
  | .pull b u => (advance x.cursor b).frames + u - x.arrived

def surplus (x : State) : Event → Nat
  | .push n u => x.arrived + n + u - x.cursor.frames
  | .pull .. => 0

def peak (f : State → Event → Nat) : State → List Event → Nat
  | _, [] => 0
  | x, e :: es => max (f x e) (peak f (next x e) es)

theorem peaks_iff {initial cap : Nat} (h : initial ≤ cap)
    (x : State) (es : List Event) :
    Every (Fits initial cap) x es ↔
    peak deficit x es ≤ initial ∧ initial + peak surplus x es ≤ cap := by
  induction es generalizing x with
  | nil => simp [Every, peak, h]
  | cons e es ih =>
    rw [Every, ih, peak, peak]
    cases e <;> simp only [Fits, deficit, surplus] <;> omega

theorem trace_safe {initial cap : Nat} (hc : cap ≤ 1048576) (base : Nat)
    (es : List Event) (valid : Every Valid start es)
    (low : peak deficit start es ≤ initial)
    (high : initial + peak surplus start es ≤ cap) :
    FaultFree base initial cap start es := by
  have h : initial ≤ cap := by omega
  have s : Safe initial cap start := by simp [Safe, start, constants.2.1, h]
  exact exact_budget hc base s valid ((peaks_iff h start es).mpr ⟨low, high⟩)

/-- A run can never outrun its source. Each valid output needs at least
    one input frame. Once capture stalls, no finite reserve lasts forever. -/
theorem supply_bound {base initial cap : Nat} {x : State} {es : List Event}
    (prior : x.played ≤ x.cursor.frames) (valid : Every Valid x es)
    (safe : FaultFree base initial cap x es) :
    let last := es.foldl next x
    last.played ≤ initial + last.arrived ∧
    initial + last.arrived ≤ cap + last.cursor.frames := by
  induction es generalizing x with
  | nil =>
    have h := safe.2
    simp only [Safe, List.foldl_nil] at *
    exact ⟨by omega, h.2.2⟩
  | cons e es ih =>
    obtain ⟨v, vs⟩ := valid
    obtain ⟨⟨_, rest⟩, final⟩ := safe
    apply ih _ vs ⟨rest, final⟩
    cases e with
    | push => exact prior
    | pull b u =>
      have amount := Nat.mul_le_mul_left b.outputs v.2.2.1
      have need : b.outputs ≤ consumed x.cursor.rem b.step b.outputs := by
        unfold unit scale at amount
        unfold consumed tick unit scale
        omega
      simp only [next, advance]
      omega

/-- With fresh observations and legal packet sizes the peak conditions
    are necessary as well. This does not assume the PI step trace stays
    fixed when rerunning a device at a different target. -/
def Serial (cap : Nat) (_ : State) : Event → Prop
  | .push n u => n ≤ cap ∧ u = 0
  | .pull _ u => u = 0

private theorem necessary {initial cap : Nat} (hc : cap ≤ 1048576)
    {base : Nat} {es : List Event} {x : State} (s : Safe initial cap x)
    (v : Every Valid x es) (fresh : Every (Serial cap) x es)
    (passes : Every (Passes base initial cap) x es) :
    Every (Fits initial cap) x es := by
  induction es generalizing x with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨h, vs⟩ := v
    obtain ⟨f, fs⟩ := fresh
    obtain ⟨p, ps⟩ := passes
    have fit : Fits initial cap x e := by
      obtain ⟨hr, low, high⟩ := s
      cases e with
      | push n u =>
        obtain ⟨hn, hu⟩ := f
        subst u
        simp only [Passes, Nat.sub_zero] at p
        have ok := (push_admission (w := base+initial+x.arrived)
          (r := base+x.cursor.frames) (by omega) hc (by omega) hn).mp p
        unfold Fits
        omega
      | pull b u =>
        change u = 0 at f
        subst u
        obtain ⟨_, hm, lo, hi, _⟩ := h
        have ok := (admission hr lo hi hm _).2.mp p.1
        simp only [Nat.sub_zero] at ok
        rw [u32_distance (by omega) (by unfold scale; omega)] at ok
        simp only [Fits, advance]
        omega
    exact ⟨fit, ih (admit hc s h fit base).2 vs fs ps⟩

theorem serial_iff {initial cap : Nat} (hc : cap ≤ 1048576) (hi : initial ≤ cap)
    (base : Nat) (es : List Event) (valid : Every Valid start es)
    (fresh : Every (Serial cap) start es) :
    FaultFree base initial cap start es ↔
    peak deficit start es ≤ initial ∧ initial + peak surplus start es ≤ cap := by
  have s : Safe initial cap start := by simp [Safe, start, constants.2.1, hi]
  exact ⟨fun h => (peaks_iff hi start es).mp (necessary hc s valid fresh h.1),
         fun h => trace_safe hc base es valid h.1 h.2⟩

/-- Between the last below-target observation and the first playing
    observation allow a whole burst, including any packets already in flight.
    For an initially empty ring the previous observation can be zero. -/
theorem priming {l : Limits} {target cap burst prior added : Nat}
    (reserve : l.lag + l.error + (l.maxPull*l.rate + unit-1)/unit ≤ target)
    (room : target + burst - 1 + l.lead + l.error ≤ cap)
    (waiting : prior < target) (bound : added ≤ burst)
    (ready : target ≤ prior + added) :
    (∀ n ≤ added, prior + n ≤ cap) ∧ Sized l (prior + added) cap := by
  unfold Sized
  exact ⟨fun _ _ => by omega, by omega, by omega⟩

end Buffer
