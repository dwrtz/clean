import Std

/-!
# Fixed-point model for the asynchronous 48 kHz → 44.1 kHz converter

One input frame is 147 × 2³² integer ticks. A successful pull of m output
frames uses a constant increment s for that block. The bounded cursor r
carries the remaining fractional frame across rate changes. All arithmetic
in this model uses mathematical integers. The explicit bounds below apply
to the implementation's finite integers. The model treats samples and
filter results abstractly and assumes correct publication of FIFO slots.
-/
namespace Async48

def scale : Nat := 4294967296
def unit : Nat := 147 * scale
def nominal : Nat := 160 * scale
def upper : Nat := 162 * scale

def tick (r s j : Nat) := r + j*s
def consumed (r s m : Nat) := tick r s m / unit
def residue (r s m : Nat) := tick r s m % unit
def phase (r s j : Nat) := residue r s j / scale
def subphase (r s j : Nat) := residue r s j % scale
def first (p : Nat) := min 143 (p-1)

theorem constants : scale = 2^32 ∧ 0 < unit ∧ unit < nominal ∧ nominal < upper := by
  decide

theorem division (r s m : Nat) :
    tick r s m = unit * consumed r s m + residue r s m ∧ residue r s m < unit :=
  ⟨(Nat.div_add_mod _ _).symm, Nat.mod_lt _ constants.2.1⟩

theorem nominal_period {r : Nat} (hr : r < unit) :
    consumed r nominal 147 = 160 ∧ residue r nominal 147 = r ∧
    consumed r nominal 44100 = 48000 ∧ residue r nominal 44100 = r := by
  unfold consumed residue tick nominal unit scale at *
  omega

/-- At nominal rate, a fresh cursor visits exactly the old integer phases. -/
theorem nominal_samples (j : Nat) :
    consumed 0 nominal j = (160*j)/147 ∧ phase 0 nominal j = (160*j)%147 ∧
    subphase 0 nominal j = 0 := by
  unfold phase subphase residue consumed tick nominal unit scale
  omega

/-- Fixed-point increments charge the consumed frames plus the returned
cursor, with no additional rounding when a block is split. -/
theorem split (r s a b : Nat) :
    consumed r s (a+b) = consumed r s a + consumed (residue r s a) s b ∧
    residue r s (a+b) = residue (residue r s a) s b := by
  have chunk := (division r s a).1
  have h : tick r s (a+b) = tick (residue r s a) s b + unit * consumed r s a := by
    unfold tick at *
    rw [Nat.add_mul]
    omega
  unfold consumed residue
  rw [h, Nat.add_mul_div_left _ _ constants.2.1, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

theorem range {r s m : Nat} (hr : r < unit) (hs : unit ≤ s)
    (hmax : s ≤ upper) (hm : m ≤ 256) :
    m ≤ consumed r s m ∧ consumed r s m ≤ 283 ∧
    m*s < 2^64 ∧ tick r s m < 2^64 ∧ tick r s m + unit - 1 < 2^64 := by
  have lo := Nat.mul_le_mul_left m hs
  have hi := Nat.mul_le_mul hm hmax
  unfold consumed tick unit upper scale at *
  omega

theorem frame_steps {s : Nat} (hs : unit ≤ s) (hmax : s ≤ upper) (r j : Nat) :
    consumed r s j + 1 ≤ consumed r s (j+1) ∧
    consumed r s (j+1) ≤ consumed r s j + 2 := by
  unfold consumed tick unit upper scale at *
  rw [Nat.succ_mul j s]
  omega

theorem newest {s m j : Nat} (hs : unit ≤ s) (r : Nat) (hj : j < m) :
    j ≤ consumed r s j ∧ consumed r s j < consumed r s m := by
  have lo := Nat.mul_le_mul_left j hs
  have hi := Nat.mul_le_mul_right s hj
  rw [Nat.succ_mul] at hi
  unfold consumed tick unit scale at *
  omega

/-- Output slots precede the unread suffix. A captured tile is needed
because the FIR also uses older inputs. -/
theorem in_place {s A B : Nat} (hs : unit ≤ s) (h : B ≤ A) (r m : Nat) :
    B+m ≤ A+consumed r s m ∧
    ∀ j < m, B+j ≤ A+consumed r s j ∧ A+consumed r s j < A+consumed r s m := by
  have lo := (newest hs r (Nat.lt_succ_self m)).1
  refine ⟨by omega, fun j hj => ?_⟩
  have idx := newest hs r hj
  omega

/-- All four rows refer to one causal FIR window, including the two
one-sided boundary stencils. The interpolation coordinate is below 4. -/
theorem stencil (r s j : Nat) :
    let p := phase r s j
    let l := first p
    p < 147 ∧ l ≤ p ∧ p < l+4 ∧ subphase r s j < scale ∧
    (p-l)*scale + subphase r s j < 4*scale ∧
    tick r s j = unit * consumed r s j + scale*p + subphase r s j ∧
    ∀ k < 4, l+k < 147 := by
  have h := division r s j
  dsimp only [phase, first, subphase]
  unfold unit scale at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,fun _ _ => by omega⟩

theorem window {s m j T k : Nat} (hs : unit ≤ s) (hj : j < m)
    (ht : 0 < T) (hk : k < 4) (r : Nat) :
    let i := consumed r s j
    let n := consumed r s m
    let row := first (phase r s j) + k
    i + T ≤ T-1+n ∧ (∀ a < T, i+a < T-1+n ∧ row*T+a < 147*T) ∧
    ∀ a < T-1, n+a < T-1+n := by
  have idx := newest hs r hj
  have hrow := (stencil r s j).2.2.2.2.2.2 k hk
  have bound := Nat.mul_le_mul_right T hrow
  rw [Nat.succ_mul] at bound
  dsimp only
  exact ⟨by omega,fun _ _ => by omega,fun _ _ => by omega⟩

structure Block where
  outputs : Nat
  step : Nat

structure Cursor where
  frames : Nat
  rem : Nat

def advance (c : Cursor) (b : Block) : Cursor :=
  ⟨c.frames + consumed c.rem b.step b.outputs, residue c.rem b.step b.outputs⟩

def time (c : Cursor) := unit*c.frames + c.rem

def charge (bs : List Block) := (bs.map fun b => b.outputs*b.step).sum

theorem advance_time (c : Cursor) (b : Block) :
    time (advance c b) = time c + b.outputs*b.step ∧ (advance c b).rem < unit := by
  have d := division c.rem b.step b.outputs
  unfold tick at d
  simp only [advance, time, Nat.mul_add]
  omega

/-- The cursor at any callback boundary is the quotient and remainder
of all previous commanded increments, independently of rate changes. -/
theorem cumulative (c : Cursor) (hc : c.rem < unit) (bs : List Block) :
    let final := bs.foldl advance c
    let total := time c + charge bs
    time final = total ∧ final.frames = total/unit ∧ final.rem = total%unit ∧
    final.rem < unit := by
  induction bs generalizing c with
  | nil =>
    simp only [List.foldl_nil, charge, List.map_nil, List.sum_nil, Nat.add_zero]
    unfold time unit scale at *
    exact ⟨trivial,by omega,by omega,hc⟩
  | cons b bs ih =>
    have d := advance_time c b
    have next := ih (advance c b) d.2
    simp only [List.foldl_cons, charge, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    rw [← d.1]
    exact next

/-- The local FIR start, phase and fractional coordinate agree with the
global stream time at each output, even after a step change. -/
theorem rebase (c : Cursor) (s j : Nat) :
    let x := time c + j*s
    x/unit = c.frames + consumed c.rem s j ∧
    x%unit / scale = phase c.rem s j ∧ x%unit % scale = subphase c.rem s j := by
  dsimp only [time, consumed, tick, phase, subphase, residue]
  rw [Nat.add_assoc, Nat.add_comm (unit*c.frames), Nat.add_mul_div_left _ _ constants.2.1,
      Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl, rfl⟩

/-- A full pull may cover several tiles. Division can be deferred until
after the entire pull without intermediate integer overflow. -/
theorem pull_bounds {r s m : Nat} (hr : r < unit) (hs : unit ≤ s)
    (hmax : s ≤ upper) (hm : m ≤ 4096) :
    m ≤ consumed r s m ∧ consumed r s m ≤ 4514 ∧
    m*s < 2^64 ∧ tick r s m < 2^64 ∧ tick r s m + unit - 1 < 2^64 := by
  have lo := Nat.mul_le_mul_left m hs
  have hi := Nat.mul_le_mul hm hmax
  unfold consumed tick unit upper scale at *
  omega

/-!
## Queue model

The queue uses absolute natural-number counters as ghost state. The two
32-bit cursors are their residues modulo 2³². The producer can observe an
old read counter, the consumer an old write counter. A snapshot is assumed
to belong to the same stream epoch and to have a valid bounded distance.
-/
def distance (w r : Nat) := (w%scale + scale - r%scale)%scale
def slot (x k : Nat) := x%scale &&& (2^k-1)

/-- Unsigned subtraction recovers occupancy even across arbitrarily many
wraps, because the absolute distance is strictly below the modulus. -/
theorem wrap_distance {w r : Nat} (hr : r ≤ w) (hgap : w-r < scale) :
    distance w r = w-r := by
  let d := w-r
  have hw : w = r+d := by omega
  unfold distance
  rw [hw, ← Nat.mod_add_mod, Nat.add_sub_cancel_left]
  by_cases sum : r%scale+d < scale
  · rw [Nat.mod_eq_of_lt sum]
    have hm : r%scale+d+scale-r%scale = scale+d := by omega
    rw [hm, Nat.mod_eq_sub_mod (by omega), Nat.add_sub_cancel_left]
    exact Nat.mod_eq_of_lt hgap
  · rw [Nat.mod_eq_sub_mod (a:=r%scale+d) (b:=scale) (by omega)]
    have small := Nat.mod_lt r (show 0 < scale by decide)
    have hd : d < scale := hgap
    rw [Nat.mod_eq_of_lt (show r%scale+d-scale < scale by omega)]
    have hm : r%scale+d-scale+scale-r%scale = d := by omega
    rw [hm, Nat.mod_eq_of_lt hd]

theorem wrapped_add (x n : Nat) : (x%scale+n)%scale = (x+n)%scale :=
  Nat.mod_add_mod _ _ _

theorem mask {k : Nat} (hk : k ≤ 20) (x : Nat) :
    slot x k = x%(2^k) ∧ slot x k < 2^k := by
  have dvd : 2^k ∣ scale := Nat.pow_dvd_pow 2 (show k ≤ 32 by omega)
  unfold slot
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd x dvd]
  exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Two live frame positions cannot alias one masked storage slot. -/
theorem distinct_slots {k a b : Nat} (hk : k ≤ 20) (hab : a < b)
    (hlive : b < a + 2^k) : slot a k ≠ slot b k := by
  rw [(mask hk a).1, (mask hk b).1]
  intro eq
  have ha := Nat.div_add_mod a (2^k)
  have hb := Nat.div_add_mod b (2^k)
  have lt : a / 2^k < b / 2^k := by
    apply Nat.lt_of_not_ge
    intro h
    have le := Nat.mul_le_mul_left (2^k) h
    omega
  have gap := Nat.mul_le_mul_left (2^k) lt
  rw [Nat.mul_succ] at gap
  omega

structure Queue where
  read : Nat
  written : Nat

def Queue.used (q : Queue) := q.written-q.read
def Queue.safe (q : Queue) (cap : Nat) := q.read ≤ q.written ∧ q.used ≤ cap

def Queue.push (q : Queue) (cap packet : Nat) :=
  if packet ≤ cap-q.used then {q with written := q.written+packet} else q

def Queue.retire (q : Queue) (n : Nat) := {q with read := q.read+n}

theorem occupancy {q : Queue} {cap : Nat} (h : q.safe cap) (hc : cap ≤ 1048576) :
    distance q.written q.read = q.used ∧
    distance q.written q.read ≤ cap := by
  have gap : q.written-q.read < scale := by
    unfold Queue.safe Queue.used at h
    unfold scale
    omega
  rw [wrap_distance h.1 gap]
  exact ⟨rfl,h.2⟩

theorem publish {q : Queue} {cap packet : Nat} (h : q.safe cap)
    (fits : packet ≤ cap-q.used) :
    (q.push cap packet).safe cap ∧ (q.push cap packet).read = q.read ∧
    (q.push cap packet).used = q.used + packet := by
  unfold Queue.push
  rw [if_pos fits]
  unfold Queue.safe Queue.used at *
  dsimp only
  omega

theorem reject {q : Queue} {cap packet : Nat} (full : cap-q.used < packet) :
    q.push cap packet = q := by
  unfold Queue.push
  rw [if_neg (by omega)]

/-- For any accepted packet, a destination index differs from every
currently live slot, including when the packet straddles a counter wrap. -/
theorem no_overwrite {q : Queue} {k packet i j : Nat} (hk : k ≤ 20)
    (h : q.safe (2^k)) (fits : packet ≤ 2^k-q.used)
    (hi : i < q.used) (hj : j < packet) :
    slot (q.read+i) k ≠ slot (q.written+j) k := by
  unfold Queue.safe Queue.used at *
  exact distinct_slots hk (by omega) (by omega)

theorem release_slots {q : Queue} {cap n : Nat} (h : q.safe cap) (ok : n ≤ q.used) :
    (q.retire n).safe cap ∧ (q.retire n).used = q.used-n ∧
    (q.retire n).written = q.written ∧ (q.retire n).read = q.read+n := by
  unfold Queue.retire Queue.safe Queue.used at *
  dsimp only
  omega

theorem flush {q : Queue} {cap : Nat} (h : q.safe cap) :
    (q.retire q.used).safe cap ∧ (q.retire q.used).used = 0 ∧
    (q.retire q.used).read = q.written := by
  have step := release_slots h (Nat.le_refl q.used)
  have hi := h.1
  refine ⟨step.1,?_,?_⟩
  · rw [step.2.1,Nat.sub_self]
  · rw [step.2.2.2]
    unfold Queue.used
    omega

theorem prime (q : Queue) : q.retire 0 = q := rfl

/-- Seeing a stale read cursor can cause an unnecessary rejection.
An accepted packet still fits when the consumer has since advanced. -/
theorem concurrent_push {q p : Queue} {cap packet : Nat}
    (h : q.safe cap) (same : q.written = p.written)
    (moved : q.read ≤ p.read) (valid : p.read ≤ p.written)
    (fits : packet ≤ cap-q.used) :
    packet ≤ cap-p.used ∧ (p.push cap packet).safe cap := by
  have base : p.safe cap := by
    unfold Queue.safe Queue.used at *
    omega
  have fresh : packet ≤ cap-p.used := by
    unfold Queue.used at *
    omega
  exact ⟨fresh,(publish base fresh).1⟩

/-- A consumer can release the observed prefix without touching any frames
that arrived during rendering. This includes flushing the entire snapshot. -/
theorem concurrent_pull {q p : Queue} {cap n : Nat}
    (h : p.safe cap) (same : q.read = p.read)
    (moved : q.written ≤ p.written) (valid : q.read ≤ q.written)
    (ok : n ≤ q.used) :
    (p.retire n).safe cap ∧
    (p.retire n).used = (q.used-n) + (p.written-q.written) := by
  have fresh : n ≤ p.used := by
    unfold Queue.used at *
    omega
  have step := release_slots h fresh
  refine ⟨step.1, ?_⟩
  rw [step.2.1]
  unfold Queue.used at *
  omega

/-! ## Integer implementation correspondence -/

/-- Unsigned 32-bit subtraction of the published cursors. -/
theorem u32_distance {w r : Nat} (hr : r ≤ w) (hgap : w-r < scale) :
    (UInt32.ofNat w - UInt32.ofNat r).toNat = w-r := by
  rw [UInt32.toNat_sub,UInt32.toNat_ofNat',UInt32.toNat_ofNat']
  have small := Nat.mod_lt r (show 0 < 2^32 by decide)
  rw [show 2^32 - r%2^32 + w%2^32 = w%2^32 + 2^32 - r%2^32 by omega]
  exact wrap_distance hr hgap

theorem u32_advance (x n : Nat) :
    (UInt32.ofNat x + UInt32.ofNat n).toNat = (x+n)%scale := by
  rw [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.toNat_ofNat',← Nat.add_mod]
  rfl

theorem u32_mask {k : Nat} (hk : k ≤ 20) (x : Nat) :
    (UInt32.ofNat x &&& UInt32.ofNat (2^k-1)).toNat = x%(2^k) := by
  have small := Nat.pow_le_pow_right (show 2 > 0 by decide) hk
  rw [UInt32.toNat_and,UInt32.toNat_ofNat',UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (show 2^k-1 < 2^32 by omega)]
  exact (mask hk x).1

/-- Finite evaluation of r + m*s equals the mathematical sum. -/
theorem u64_tick {r s m : Nat} (hr : r < unit) (hs : unit ≤ s)
    (hmax : s ≤ upper) (hm : m ≤ 4096) :
    (UInt64.ofNat r + UInt64.ofNat m * UInt64.ofNat s).toNat = tick r s m := by
  have bound := pull_bounds hr hs hmax hm
  have small : unit < 2^64 := by decide
  have high : upper < 2^64 := by decide
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_mul,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show r < 2^64 by omega),
      Nat.mod_eq_of_lt (show m < 2^64 by omega),
      Nat.mod_eq_of_lt (show s < 2^64 by omega),
      Nat.mod_eq_of_lt bound.2.2.1]
  exact Nat.mod_eq_of_lt bound.2.2.2.1

/-- The C kernel extracts the whole tick by a shift, then a 32-bit cast.
The low word contains the subphase. -/
theorem u64_parts {r s j : Nat} (hr : r < unit) (hs : unit ≤ s)
    (hmax : s ≤ upper) (hj : j ≤ 4096) :
    let x := UInt64.ofNat r + UInt64.ofNat j * UInt64.ofNat s
    let t := (x >>> 32).toUInt32.toNat
    t/147 = consumed r s j ∧ t%147 = phase r s j ∧
    x.toUInt32.toNat = subphase r s j := by
  have small : tick r s j / scale < scale := by
    have bound := (pull_bounds hr hs hmax hj).2.2.2.1
    unfold scale
    omega
  dsimp only
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_toUInt32,
      u64_tick hr hs hmax hj]
  change ((tick r s j >>> 32)%scale)/147 = _ ∧
        ((tick r s j >>> 32)%scale)%147 = _ ∧ tick r s j%scale = _
  rw [Nat.shiftRight_eq_div_pow, ← constants.1, Nat.mod_eq_of_lt small]
  unfold consumed phase subphase residue unit
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm scale 147, Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_mod]
  exact ⟨rfl,rfl,rfl⟩

/-!
## Controller envelope

These statements bound a command after saturation and a per-pull slew
limit in an exact, signed integer model. The step bound allows rounding
of the full ±2,000 ppm envelope to the surrounding integer ticks. No
claim is made here about floating-point PI stability or clock convergence.
-/
def clamp (lo hi x : Int) := min hi (max lo x)
def slew (limit increment previous demand : Int) :=
  clamp (previous-increment) (previous+increment) (clamp (-limit) limit demand)

theorem clamp_bounds {lo hi : Int} (h : lo ≤ hi) (x : Int) :
    lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi ∧
    (lo ≤ x → x ≤ hi → clamp lo hi x = x) := by
  unfold clamp
  omega

theorem slew_bounds {limit increment previous : Int}
    (hp : -limit ≤ previous) (hq : previous ≤ limit) (hi : 0 ≤ increment) (demand : Int) :
    let u := slew limit increment previous demand
    (-limit ≤ u) ∧ u ≤ limit ∧ -increment ≤ u-previous ∧ u-previous ≤ increment ∧
    (previous ≤ demand → previous ≤ u ∧ u ≤ demand) ∧
    (demand ≤ previous → demand ≤ u ∧ u ≤ previous) := by
  dsimp only [slew,clamp]
  omega

theorem command_bounds {s : Nat} (lo : (nominal * 998000)/1000000 ≤ s)
    (hi : s ≤ (nominal * 1002000 + 999999)/1000000) :
    unit ≤ s ∧ s ≤ upper := by
  unfold unit upper nominal scale at *
  omega

/-! ## Parallel work decomposition -/

/-- A rebased worker sees the same integer window, phase and interpolation
fraction as the main thread for every sample in its assigned range. -/
theorem worker_index (r s j a : Nat) :
    let t := residue r s j
    consumed r s (j+a) = consumed r s j + consumed t s a ∧
    phase r s (j+a) = phase t s a ∧ subphase r s (j+a) = subphase t s a := by
  unfold phase subphase
  rw [(split r s j a).2]
  exact ⟨(split r s j a).1, rfl, rfl⟩

def span (r s j len T : Nat) :=
  (tick r s j + s*(len-1))/unit - consumed r s j + T

theorem span_size {s len : Nat} (hs : s ≤ upper) (hl : 0 < len) (r j T : Nat) :
    consumed r s j + span r s j len T = consumed r s (j+len-1) + T ∧
    span r s j len T ≤ (162*len)/147 + T := by
  have growth := Nat.mul_le_mul_right (len-1) hs
  have eq : tick r s (j+len-1) = tick r s j + s*(len-1) := by
    unfold tick
    rw [Nat.add_sub_assoc hl, Nat.add_mul, Nat.mul_comm s, Nat.add_assoc]
  unfold span consumed
  rw [eq]
  unfold upper unit scale at *
  omega

theorem worker_window {s j len m T : Nat} (hs : unit ≤ s) (hs' : s ≤ upper)
    (hl : 0 < len) (he : j+len ≤ m) (ht : 0 < T) (r : Nat) :
    consumed r s j + span r s j len T ≤ T-1+consumed r s m ∧
    ∀ a < len, ∀ lane < T,
      consumed (residue r s j) s a + lane < span r s j len T := by
  have sz := (span_size hs' hl r j T).1
  have fit := newest hs r (show j+len-1 < m by omega)
  refine ⟨by omega, ?_⟩
  intro a ha lane hk
  have mono := Nat.mul_le_mul_right s (show j+a ≤ j+len-1 by omega)
  have idx : consumed r s (j+a) ≤ consumed r s (j+len-1) :=
    Nat.div_le_div_right (Nat.add_le_add_left mono r)
  have loc := (worker_index r s j a).1
  omega

/-- The shared floor partition gives contiguous ranges, which split at
each channel boundary before packing source windows. -/
def cut (total workers rank : Nat) := total*rank/workers
def spanLen (pos stop m : Nat) := min (stop-pos) (m-pos%m)

/-- If the mean work per rank fits in cap, so does every rounded rank. -/
theorem cut_gap {total cap workers : Nat} (hw : 0 < workers)
    (fits : total ≤ cap*workers) (rank : Nat) :
    cut total workers (rank+1) ≤ cut total workers rank + cap := by
  unfold cut
  have start := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (total*rank/workers))
  rw [Nat.succ_mul] at start
  apply (Nat.div_le_iff_le_mul hw).mpr
  rw [Nat.add_mul,Nat.mul_succ]
  omega

def roundedUp (n d : Nat) := (n+d-1)/d

theorem rounded_fits (n : Nat) {d : Nat} (hd : 0 < d) : n ≤ roundedUp n d * d := by
  have step := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n+d-1)/d))
  rw [Nat.succ_mul] at step
  unfold roundedUp
  omega

def packed (r s T m stop pos : Nat) : Nat :=
  if _h : pos < stop ∧ 0 < m then
    let len := spanLen pos stop m
    span r s (pos%m) len T + packed r s T m stop (pos+len)
  else 0
termination_by stop-pos
decreasing_by
  have lt := Nat.mod_lt pos _h.2
  unfold spanLen
  omega

/-- An upper bound on how many channel windows remain to pack. -/
def windowsLeft (m stop pos : Nat) :=
  if pos < stop then stop/m - pos/m + 1 else 0

theorem packed_bound {s : Nat} (hs : s ≤ upper) (r T m stop pos : Nat) :
    packed r s T m stop pos ≤ (162*(stop-pos))/147 + windowsLeft m stop pos * T := by
  rw [packed]
  split
  · rename_i h
    let len := spanLen pos stop m
    have modlt := Nat.mod_lt pos h.2
    have hl : 0 < len := by unfold len spanLen; omega
    have endAt : pos+len ≤ stop := by unfold len spanLen; omega
    have step : windowsLeft m stop (pos+len) + 1 ≤ windowsLeft m stop pos := by
      unfold windowsLeft
      rw [if_pos h.1]
      split
      · rename_i notLast
        have whole : len = m-pos%m := by unfold len spanLen at *; omega
        have stopLast := Nat.div_le_div_right (c:=m) endAt
        have jump : pos/m < (pos+len)/m := by
          have ident := Nat.mod_add_div pos m
          have low := (Nat.div_lt_iff_lt_mul (x:=pos+len) (y:=pos/m+1) h.2)
          rw [Nat.succ_mul,Nat.mul_comm (pos/m)] at low
          omega
        omega
      · omega
    have room := Nat.mul_le_mul_right T step
    rw [Nat.succ_mul] at room
    have ih := packed_bound hs r T m stop (pos+len)
    change span r s (pos%m) len T + packed r s T m stop (pos+len) ≤ _
    have sz := (span_size hs hl r (pos%m) T).2
    omega
  · exact Nat.zero_le _
termination_by stop-pos
decreasing_by omega

/-- The exact reusable slot formula. 'work' excludes any suffix reserved
for the caller. This bounds both the result and concatenated source copies. -/
theorem helper_capacity {s C m tile workers work : Nat} (hs : s ≤ upper)
    (hm : m ≤ tile)
    (hw : 0 < workers) (ht : work ≤ C*m) (rank r T : Nat) :
    let lo := cut work workers rank
    let hi := cut work workers (rank+1)
    let cap := roundedUp (C*tile) workers
    let windows := roundedUp C workers + 1
    hi-lo ≤ cap ∧ packed r s T m hi lo ≤ (162*cap)/147 + windows*T := by
  have bound := Nat.le_trans (Nat.le_trans ht (Nat.mul_le_mul_left C hm))
      (rounded_fits _ hw)
  have gap := cut_gap hw bound rank
  have ch := Nat.le_trans ht (Nat.mul_le_mul_right m (rounded_fits C hw))
  rw [Nat.mul_right_comm] at ch
  have rows := cut_gap hw ch rank
  let lo := cut work workers rank
  let hi := cut work workers (rank+1)
  have wins : windowsLeft m hi lo ≤ roundedUp C workers + 1 := by
    unfold windowsLeft
    split
    · rename_i nonempty
      have hm0 : 0 < m := by
        by_cases h : m = 0
        · simp [h] at rows
          unfold lo hi at nonempty
          omega
        omega
      have start := (Nat.div_lt_iff_lt_mul hm0).mp (Nat.lt_succ_self (lo/m))
      rw [Nat.succ_mul] at start
      have stopAt : hi/m ≤ lo/m + roundedUp C workers := by
        apply (Nat.div_le_iff_le_mul hm0).mpr
        rw [Nat.add_mul]
        change hi ≤ lo + _ at rows
        omega
      omega
    · omega
  have space := Nat.mul_le_mul_right T wins
  have enough := packed_bound hs r T m hi lo
  unfold hi lo at enough space
  dsimp only
  omega

/-! ## Pull admission, safety of a running tile, and fill feedback -/

/-- Worst-case rounding used both for the initial priming threshold and
for the per-channel scratch allocation. -/
theorem target_bound {r m maxPull s maxStep target : Nat}
    (hr : r < unit) (hm : m ≤ maxPull) (hs : s ≤ maxStep)
    (ht : (maxPull*maxStep+unit-1)/unit ≤ target) :
    consumed r s m ≤ target := by
  have prod := Nat.mul_le_mul hm hs
  unfold consumed tick unit scale at *
  omega

theorem scratch_capacity {r s m tile T : Nat} (hr : r < unit) (hs : s ≤ upper)
    (hm : m ≤ tile) (ht : 0 < T) :
    let maxIn := (162*tile+146)/147
    let pitch := (maxIn+T-1+15)/16*16
    consumed r s m ≤ maxIn ∧ T-1+consumed r s m ≤ pitch := by
  have prod := Nat.mul_le_mul hm hs
  dsimp only
  unfold consumed tick unit upper scale at *
  omega

/-- With the first contiguous copy starting at pos, every subsequent
element maps either into that run or into the run restarting at zero. -/
theorem ring_copies {x n k : Nat} (hk : k ≤ 20) (hn : n ≤ 2^k) :
    let cap := 2^k
    let pos := slot x k
    let firstRun := min n (cap-pos)
    pos+firstRun ≤ cap ∧ n-firstRun ≤ pos ∧
    ∀ i < n, slot (x+i) k = if i < firstRun then pos+i else i-firstRun := by
  have small := (mask hk x).2
  rw [(mask hk x).1] at small
  dsimp only
  rw [(mask hk x).1]
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  rw [(mask hk (x+i)).1, ← Nat.mod_add_mod x (2^k) i]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

/-- A whole-pull availability check covers every internal tile. The
two releases retire the same number of input frames as one release. -/
theorem split_pull {q : Queue} {cap r s a b : Nat} (h : q.safe cap)
    (ok : consumed r s (a+b) ≤ q.used) :
    let q' := q.retire (consumed r s a)
    let nr := consumed (residue r s a) s b
    q'.safe cap ∧ nr ≤ q'.used ∧ (q'.retire nr).safe cap ∧
      q'.retire nr = q.retire (consumed r s (a+b)) := by
  rw [(split r s a b).1] at ok
  have released := release_slots h
    (n:=consumed r s a) (by omega)
  have tail : consumed (residue r s a) s b ≤ (q.retire (consumed r s a)).used :=
    by rw [released.2.1]; omega
  refine ⟨released.1,tail,(release_slots released.1 tail).1,?_⟩
  simp only [Queue.retire,(split r s a b).1,Nat.add_assoc]

/-- Scaled occupancy before the floating-point filter. A positive change
of phase subtracts the fractional part that has already been consumed. -/
def fillTicks (frames r : Nat) : Int := (631360192512:Int)*frames - r

theorem fill_units (frames r : Nat) :
    fillTicks frames r = (unit:Int)*frames - r := by rfl

/-- The compensated occupancy evolves exactly by arrival ticks minus
commanded consumption ticks. No residual one-frame sawtooth remains. -/
theorem occupancy_feedback {q : Queue} {cap r s m : Nat} (h : q.safe cap)
    (ok : consumed r s m ≤ q.used) (arrived : Nat) :
    fillTicks ((q.retire (consumed r s m)).used+arrived) (residue r s m) =
      fillTicks q.used r + (unit:Int)*arrived - ↑(m*s) := by
  have d := (division r s m).1
  have rel := (release_slots h ok).2.1
  unfold tick unit scale at d
  unfold fillTicks unit scale
  omega

/-- Equivalent form of the symmetric double clamp applied to the current
ppm command. This identity is for signed exact arithmetic. -/
theorem slew_formula {limit increment previous : Int}
    (hp : -limit ≤ previous) (hq : previous ≤ limit) (hi : 0 ≤ increment) (demand : Int) :
    let goal := clamp (-limit) limit demand
    clamp (-limit) limit
      (previous + clamp (-increment) increment (goal-previous)) =
      slew limit increment previous demand := by
  dsimp only [slew,clamp]
  omega

/-! ## One-channel FIFO to FIR correspondence

Between discontinuities, x is the logical input prefixed with H zeros.
The queue and cursor count from this segment's start. Its physical ring
may start at any counter base, including just before a 32-bit wrap.
Correct publication means that each currently readable frame in the
ring contains the corresponding logical sample. K can be any fixed
deterministic function of phase, subphase and the chronological window.
The optional recovery gain is applied after this modeled FIR.
-/
variable {α : Type} {H : Nat}

def Captured (x history ring : Nat → α) (q : Queue) (base k H : Nat) : Prop :=
  (∀ i < H, history i = x (q.read+i)) ∧
  ∀ i < q.used, ring (slot (base+q.read+i) k) = x (q.read+H+i)

def snapshot (history ring : Nat → α) (q : Queue) (base k H j : Nat) :=
  if j < H then history j else ring (slot (base+q.read+(j-H)) k)

theorem snapshot_sample {x history ring : Nat → α} {q : Queue} {base k j : Nat}
    (h : Captured x history ring q base k H) (hj : j < H+q.used) :
    snapshot history ring q base k H j = x (q.read+j) := by
  unfold snapshot
  split
  · exact h.1 j (by assumption)
  · rw [h.2 (j-H) (by omega),show q.read+H+(j-H) = q.read+j by omega]

/-- The retained suffix is exactly the next history. This covers the case
n < H where the history update overlaps its source. -/
theorem retain {x history ring : Nat → α} {q : Queue} {base k n : Nat}
    (h : Captured x history ring q base k H) (ok : n ≤ q.used) :
    Captured x (fun i => snapshot history ring q base k H (n+i)) ring (q.retire n) base k H := by
  unfold Captured Queue.retire
  dsimp only [Queue.used]
  constructor
  · intro i hi
    rw [snapshot_sample h (by omega),Nat.add_assoc]
  · intro i hi
    have hp : n+i < q.used := by unfold Queue.used; omega
    rw [show base+(q.read+n)+i = base+q.read+(n+i) by omega, h.2 _ hp,
        show q.read+n+H+i = q.read+H+(n+i) by omega]

abbrev Kernel (α : Type) (H : Nat) := Nat → Nat → (Fin (H+1) → α) → α

def reference (K : Kernel α H) (x : Nat → α) (t : Nat) : α :=
  K (t%unit/scale) (t%unit%scale) (fun a => x (t/unit + a.val))

def filtered (K : Kernel α H) (history ring : Nat → α) (q : Queue)
    (base k r s j : Nat) : α :=
  K (phase r s j) (subphase r s j)
    (fun a => snapshot history ring q base k H (consumed r s j + a.val))

/-- Each emitted sample equals evaluation at the global commanded time. -/
theorem fifo_to_fir {x history ring : Nat → α} {q : Queue} {base k r s m : Nat}
    (h : Captured x history ring q base k H)
    (hs : unit ≤ s) (ok : consumed r s m ≤ q.used) (K : Kernel α H) :
    (∀ j < m, filtered K history ring q base k r s j =
       reference K x (time ⟨q.read,r⟩ + j*s)) ∧
    Captured x (fun i => snapshot history ring q base k H (consumed r s m+i))
      ring (q.retire (consumed r s m)) base k H := by
  refine ⟨?_,retain h ok⟩
  intro j hj
  have idx := newest hs r hj
  have ref := rebase ⟨q.read,r⟩ s j
  unfold filtered reference
  rw [ref.1,ref.2.1,ref.2.2]
  apply congrArg
  funext a
  have ha := a.isLt
  rw [snapshot_sample h (by omega),Nat.add_assoc]

end Async48
