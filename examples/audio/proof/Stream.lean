import Std

/-!
# 48 kHz to 44.1 kHz, one planar channel

The model uses a cursor in units of 1/147 input frame and a causal FIR
with T taps. A kernel is any deterministic function of phase and the
chronological window. The proof is independent of sample type, coefficients
and the reduction tree. It does not compare floating-point kernels.

A and B are logical stream positions. Only the bounded cursor and local
indices are needed in a streaming implementation.
-/
namespace Audio48

def tick (r j : Nat) := r + 160*j
def newest (r j : Nat) := tick r j / 147
def phase (r j : Nat) := tick r j % 147
def count (r n : Nat) := (147*n + 159 - r) / 160
def residue (r n : Nat) := tick r (count r n) - 147*n

/-- The accepted indices are exactly those whose newest input exists. -/
theorem accepts (r n j : Nat) :
    j < count r n ↔ tick r j < 147*n := by
  unfold tick count
  omega

theorem endpoints {r : Nat} (hr : r < 160) (n : Nat) :
    tick r (count r n) = 147*n + residue r n ∧ residue r n < 160 ∧
    count r n ≤ n ∧ (0 < count r n → tick r (count r n - 1) < 147*n) := by
  unfold residue tick count
  omega

theorem first_count (n : Nat) : count 0 n = (147*n + 159)/160 := by
  simp [count]

theorem block_period {r : Nat} (hr : r < 160) :
    count r 160 = 147 ∧ residue r 160 = r ∧
    count r 48000 = 44100 ∧ residue r 48000 = r := by
  unfold residue tick count
  omega

theorem carry {r : Nat} (hr : r < 160) (n j : Nat) :
    tick r (count r n + j) = 147*n + tick (residue r n) j := by
  have h := (endpoints hr n).1
  unfold tick at *
  omega

theorem split_count {r : Nat} (hr : r < 160) (n m : Nat) :
    count r (n+m) = count r n + count (residue r n) m ∧
    residue r (n+m) = residue (residue r n) m := by
  have a := (endpoints hr (n+m))
  have b := (endpoints hr n)
  have c := (endpoints b.2.1 m)
  unfold tick at *
  omega

theorem split_index {r : Nat} (hr : r < 160) (n j : Nat) :
    newest r (count r n + j) = n + newest (residue r n) j ∧
    phase r (count r n + j) = phase (residue r n) j := by
  unfold newest phase
  rw [carry hr]
  omega

theorem index_bounds {r n j : Nat} (hj : j < count r n) :
    j ≤ newest r j ∧ newest r j < n ∧ phase r j < 147 ∧
    tick r j = 147 * newest r j + phase r j := by
  have h := (accepts r n j).mp hj
  unfold newest phase tick at *
  omega

theorem frame_steps (r j : Nat) :
    newest r (j+1) = newest r j + 1 + (phase r j + 13)/147 ∧
    phase r (j+1) = (phase r j + 13)%147 := by
  unfold newest phase tick
  omega

/-- Destination writes stay inside the already captured input prefix.
The output offset may trail the start of this tile. -/
theorem in_place {A B r n : Nat} (h : B ≤ A) (hr : r < 160) :
    B + count r n ≤ A+n ∧
    ∀ j < count r n, B+j ≤ A+newest r j ∧ A+newest r j < A+n := by
  have work := (endpoints hr n).2.2.1
  refine ⟨by omega, ?_⟩
  intro j hj
  have hidx := index_bounds hj
  omega

theorem scratch_bounds {T n r j : Nat} (ht : 1 ≤ T) (hj : j < count r n) :
    newest r j + T ≤ T-1+n ∧
    (∀ lane < T, newest r j + lane < T-1+n) ∧
    (∀ k < T-1, n+k < T-1+n) := by
  have hidx := index_bounds hj
  refine ⟨by omega,fun _ _ => by omega,fun _ _ => by omega⟩

theorem simd_bounds {T n r j q b lane : Nat} (ht : T = 16*q)
    (hj : j < count r n) (hb : b < q) (hlane : lane < 16) :
    newest r j + 16*b + lane < T-1+n ∧
    phase r j * T + 16*b + lane < 147*T ∧
    16*b + lane < T := by
  have hidx := index_bounds hj
  have row := Nat.mul_le_mul_right T (show phase r j + 1 ≤ 147 from hidx.2.2.1)
  rw [Nat.add_mul, Nat.one_mul] at row
  omega

/-- Bounds on per-tile arithmetic and single-precision storage in bytes. -/
theorem local_bounds {T n r : Nat} (ht : T ≤ 256) (hn : n ≤ 512) (hr : r < 160) :
    r ≤ 147*n+159 ∧ 147*n+159 ≤ 75423 ∧ count r n ≤ 471 ∧
    147*n ≤ tick r (count r n) ∧ tick r (count r n) ≤ 75423 ∧
    4*(T-1+n) ≤ 3068 ∧ 4*147*T ≤ 150528 ∧
    ∀ j < count r n, tick r j < 75264 ∧ newest r j < 512 := by
  unfold count newest tick
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,fun _ _ => by omega⟩

/-- Exact size prediction without multiplying the entire frame count by 147.
The tail numerator fits even on a platform with 16-bit unsigned integers. -/
theorem predict {r : Nat} (hr : r < 160) (n : Nat) :
    count r n = 147*(n/160) + (147*(n%160) + 159 - r)/160 ∧
    147*(n/160) ≤ n ∧ count r n ≤ n ∧
    r ≤ 147*(n%160) + 159 ∧ 147*(n%160) + 159 ≤ 23532 := by
  unfold count
  omega

/-! Workers receive half-open spans of a flattened (channel, output) grid.
The following facts concern ownership and indexing under an immutable input
snapshot. They assume that only complete results are published. -/

def cut (total workers rank : Nat) := total*rank/workers

def owns (total workers rank pos : Nat) : Prop :=
  cut total workers rank ≤ pos ∧ pos < cut total workers (rank+1)

theorem cut_mono {a b : Nat} (h : a ≤ b) (total workers : Nat) :
    cut total workers a ≤ cut total workers b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left total h)

theorem owner_unique {total workers a b pos : Nat}
    (ha : owns total workers a pos) (hb : owns total workers b pos) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have sep := cut_mono (show a+1 ≤ b from h) total workers
    exact absurd (Nat.le_trans sep hb.1) (Nat.not_le.mpr ha.2)
  · exact h
  · have sep := cut_mono (show b+1 ≤ a from h) total workers
    exact absurd (Nat.le_trans sep ha.1) (Nat.not_le.mpr hb.2)

theorem owner_exists {total workers pos : Nat} (hw : 0 < workers) (hp : pos < total) :
    ∃ a < workers, owns total workers a pos := by
  suffices aux : ∀ k, pos < cut total workers k →
      ∃ a < k, owns total workers a pos by
    exact aux workers (by simpa [cut,Nat.mul_div_cancel _ hw] using hp)
  intro k
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    intro h
    by_cases le : cut total workers k ≤ pos
    · exact ⟨k,by omega,le,h⟩
    obtain ⟨a,alt,own⟩ := ih (by omega)
    exact ⟨a,by omega,own⟩

theorem cut_bounds {C m workers rank : Nat} (hc : C ≤ 64) (hm : m ≤ 471)
    (hw : workers ≤ 32) (hr : rank < workers) :
    C*m ≤ 30144 ∧ C*m*(rank+1) ≤ 964608 ∧
    cut (C*m) workers rank ≤ cut (C*m) workers (rank+1) ∧
    cut (C*m) workers (rank+1) ≤ C*m := by
  have total := Nat.mul_le_mul hc hm
  have stop := cut_mono (show rank+1 ≤ workers from hr) (C*m) workers
  unfold cut at stop
  rw [Nat.mul_div_cancel _ (by omega)] at stop
  exact ⟨total,Nat.mul_le_mul total (by omega : rank+1 ≤ 32),cut_mono (by omega) _ _,stop⟩

/-- Split a span at the next channel boundary or worker endpoint. -/
def spanLen (pos stop m : Nat) := min (stop-pos) (m-pos%m)

theorem split_span {C m pos stop : Nat} (hp : pos < stop) (hs : stop ≤ C*m) :
    let len := spanLen pos stop m
    0 < len ∧ pos+len ≤ stop ∧ pos/m < C ∧ pos%m+len ≤ m ∧
    ∀ k < len, (pos+k)/m = pos/m ∧ (pos+k)%m = pos%m+k := by
  have hm : 0 < m := by
    by_cases h : m = 0
    · simp [h] at hs
      omega
    omega
  have lt := Nat.mod_lt pos hm
  dsimp only [spanLen]
  refine ⟨by omega,by omega,(Nat.div_lt_iff_lt_mul hm).mpr (by omega),by omega,?_⟩
  intro k hk
  have h := Nat.mod_add_div pos m
  exact (Nat.div_mod_unique hm).mpr ⟨by omega,by omega⟩

/-- A worker copies just the required source window beginning at newest r j.
Rebasing the clock leaves its fractional phase as the local starting tick. -/
theorem slice_window {T r n j len : Nat} (ht : 0 < T) (hl : 0 < len)
    (he : j+len ≤ count r n) :
    let lo := newest r j
    let hi := newest r (j+len-1) + T
    lo < hi ∧ hi ≤ T-1+n ∧ tick r j - 147*lo = phase r j ∧
    ∀ k < len, newest r (j+k) = lo + newest (phase r j) k ∧
      phase r (j+k) = phase (phase r j) k ∧
      ∀ lane < T, newest (phase r j) k + lane < hi-lo := by
  have endIdx := index_bounds (r:=r) (n:=n) (j:=j+len-1) (by omega)
  dsimp only [newest,phase,tick]
  unfold newest at endIdx
  unfold tick at endIdx
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk
  refine ⟨by omega,by omega,fun _ _ => by omega⟩

/-- Interleaving keeps distinct (frame,channel) pairs in distinct slots.
Division and remainder recover both coordinates. -/
theorem interleaved {C c f n : Nat} (hc : c < C) (hf : f < n) :
    f*C+c < n*C ∧ (f*C+c)/C = f ∧ (f*C+c)%C = c := by
  have recover := (Nat.div_mod_unique (show 0 < C by omega)
      (a:=f*C+c) (d:=f) (c:=c)).mpr ⟨by rw [Nat.add_comm,Nat.mul_comm],hc⟩
  refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ?_,recover⟩
  rwa [recover.1]

/-- The caller owns the final rank plus an optional reserved suffix. -/
def assigned (total reserve workers rank pos : Nat) : Prop :=
  rank < workers ∧ cut (total-reserve) workers rank ≤ pos ∧
    pos < (if rank+1 = workers then total else cut (total-reserve) workers (rank+1))

theorem assigned_unique {total reserve workers a b pos : Nat}
    (ha : assigned total reserve workers a pos)
    (hb : assigned total reserve workers b pos) : a = b := by
  obtain ⟨aW,alo,ahi⟩ := ha
  obtain ⟨bW,blo,bhi⟩ := hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · have sep := cut_mono (show a+1 ≤ b from h) (total-reserve) workers
    rw [if_neg (by omega)] at ahi
    omega
  · exact h
  · have sep := cut_mono (show b+1 ≤ a from h) (total-reserve) workers
    rw [if_neg (by omega)] at bhi
    omega

theorem assigned_exists {total reserve workers pos : Nat}
    (hw : 0 < workers) (hp : pos < total) :
    ∃ a, assigned total reserve workers a pos := by
  by_cases tail : pos < total-reserve
  · obtain ⟨a,h,lo,hi⟩ := owner_exists hw tail
    exact ⟨a,h,lo,by split <;> assumption⟩
  · have sep := cut_mono (Nat.sub_le workers 1) (total-reserve) workers
    unfold cut at sep
    rw [Nat.mul_div_cancel _ hw] at sep
    refine ⟨workers-1,by omega,Nat.le_trans sep (by omega),?_⟩
    rw [if_pos (by omega)]
    exact hp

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

/-- The packing loop copies exactly this number of samples for one slice. -/
def span (r j len T : Nat) :=
  (tick r j + 160*(len-1))/147 - newest r j + T

theorem span_size {r j len T : Nat} (hl : 0 < len) :
    newest r j + span r j len T = newest r (j+len-1) + T ∧
    span r j len T ≤ (160*len)/147+T := by
  unfold span newest tick
  omega

def packed (r T m stop pos : Nat) : Nat :=
  if _h : pos < stop ∧ 0 < m then
    let len := spanLen pos stop m
    span r (pos%m) len T + packed r T m stop (pos+len)
  else 0
termination_by stop-pos
decreasing_by
  have lt := Nat.mod_lt pos _h.2
  unfold spanLen
  omega

/-- An upper bound on how many channel windows remain to pack. -/
def windowsLeft (m stop pos : Nat) :=
  if pos < stop then stop/m - pos/m + 1 else 0

theorem packed_bound (r T m stop pos : Nat) :
    packed r T m stop pos ≤ (160*(stop-pos))/147 + windowsLeft m stop pos * T := by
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
    have ih := packed_bound r T m stop (pos+len)
    change span r (pos%m) len T + packed r T m stop (pos+len) ≤ _
    have sz := (span_size (r:=r) (T:=T) (j:=pos%m) hl).2
    omega
  · exact Nat.zero_le _
termination_by stop-pos
decreasing_by omega

/-- The exact reusable slot formula. 'work' excludes any suffix reserved
for the caller. This bounds both the result and concatenated source copies. -/
theorem helper_capacity {C m workers work : Nat} (hm : m ≤ 471)
    (hw : 0 < workers) (ht : work ≤ C*m) (rank r T : Nat) :
    let lo := cut work workers rank
    let hi := cut work workers (rank+1)
    let cap := roundedUp (C*471) workers
    let windows := roundedUp C workers + 1
    hi-lo ≤ cap ∧ packed r T m hi lo ≤ (160*cap)/147 + windows*T := by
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
  have enough := packed_bound r T m hi lo
  unfold hi lo at enough space
  dsimp only
  omega

/-! The following transition describes one channel with a shared input/output
buffer. A tile first captures its entire input and retained history. The
snapshot remains read-only until every emitted sample has been committed. -/
variable {α : Type} {T : Nat}

abbrev Kernel (α : Type) (T : Nat) := Nat → (Fin T → α) → α

/-- Index the stream extended with h leading zero samples. -/
def padded (z : α) (x : Nat → α) (h u : Nat) :=
  if u < h then z else x (u-h)

/-- Specification over the whole input. Lane 0 is the oldest sample. -/
def reference (K : Kernel α T) (z : α) (x : Nat → α) (j : Nat) :=
  K (phase 0 j) (fun k => padded z x (T-1) (newest 0 j + k.val))

structure Channel (α : Type) where
  consumed : Nat
  produced : Nat
  r        : Nat
  history  : Nat → α
  plane    : Nat → α

def snapshot (h : Nat) (s : Channel α) (u : Nat) : α :=
  if u < h then s.history u else s.plane (s.consumed + (u-h))

def emit (K : Kernel α T) (s : Channel α) (j : Nat) :=
  K (phase s.r j) (fun k => snapshot (T-1) s (newest s.r j + k.val))

def tile (K : Kernel α T) (s : Channel α) (n : Nat) : Channel α :=
  { consumed := s.consumed + n
    produced := s.produced + count s.r n
    r := residue s.r n
    history := fun k => snapshot (T-1) s (n+k)
    plane := fun u =>
      if s.produced ≤ u ∧ u < s.produced + count s.r n then
        emit K s (u-s.produced)
      else s.plane u }

/-- A counts frames consumed before *this* call. Local plane offsets restart
at zero on each call. Every sample outside the emitted prefix is preserved. -/
structure Correct (K : Kernel α T) (z : α) (x : Nat → α)
    (A : Nat) (s : Channel α) : Prop where
  exactCount : count 0 A + s.produced = count 0 (A+s.consumed)
  cursor : s.r = residue 0 (A+s.consumed)
  localOrder : s.produced ≤ s.consumed
  history : ∀ k < T-1, s.history k = padded z x (T-1) (A+s.consumed+k)
  finished : ∀ u < s.produced, s.plane u = reference K z x (count 0 A+u)
  untouched : ∀ u, s.produced ≤ u → s.plane u = x (A+u)

variable {s : Channel α} {z : α} {x : Nat → α} {K : Kernel α T} {A : Nat}

def initial (z : α) (x : Nat → α) : Channel α :=
  ⟨0,0,0,fun _ => z,x⟩

theorem initial_correct (K : Kernel α T) (z : α) (x : Nat → α) :
    Correct K z x 0 (initial z x) := by
  refine ⟨rfl,show 0 = residue 0 0 by decide, Nat.le_refl _,?_,?_,?_⟩
  · intro k hk
    simp [initial,padded,hk]
  · exact fun _ h => absurd h (Nat.not_lt_zero _)
  · simp [initial]

/-- Reuse the cursor and history, with new input at local offset zero. -/
def rebase (s : Channel α) (input : Nat → α) : Channel α :=
  { s with consumed := 0, produced := 0, plane := input }

theorem Correct.rebase (inv : Correct K z x A s) :
    Correct K z x (A+s.consumed)
      (Audio48.rebase s (fun u => x (A+s.consumed+u))) := by
  exact ⟨rfl,inv.cursor,Nat.le_refl _,inv.history,
    fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩

theorem Correct.captured (inv : Correct K z x A s) {n u : Nat} (hu : u < T-1+n) :
    snapshot (T-1) s u = padded z x (T-1) (A+s.consumed+u) ∧
    (T-1 ≤ u → s.consumed ≤ s.consumed + (u-(T-1)) ∧
      s.consumed + (u-(T-1)) < s.consumed+n) := by
  refine ⟨?_,by omega⟩
  unfold snapshot
  split
  · exact inv.history _ (by assumption)
  · have order := inv.localOrder
    rw [inv.untouched _ (by omega),padded,if_neg (by omega)]
    congr 1
    omega

/-- Reading lane T-1-k fetches exactly the sample k frames before the newest
input, or the startup zero if that frame precedes the stream. -/
theorem Correct.causal (inv : Correct K z x A s) {n j k : Nat}
    (hj : j < count s.r n) (hk : k < T) :
    let i := A+s.consumed + newest s.r j
    snapshot (T-1) s (newest s.r j + (T-1-k)) =
      if k ≤ i then x (i-k) else z := by
  have hi := index_bounds hj
  rw [(inv.captured (n:=n) (u:=newest s.r j + (T-1-k)) (by omega)).1]
  dsimp only [padded]
  split <;> split <;> first | rfl | omega | (congr 1; omega)

theorem Correct.emitted (inv : Correct K z x A s) {n j : Nat} (hj : j < count s.r n) :
    emit K s j = reference K z x (count 0 A+s.produced+j) := by
  have pos := split_index (r:=0) (by decide) (A+s.consumed) j
  rw [← inv.exactCount,← inv.cursor] at pos
  unfold emit reference
  rw [pos.1,pos.2]
  congr 1
  funext k
  have hi := index_bounds hj
  rw [(inv.captured (n:=n) (u:=newest s.r j + k.val) (by omega)).1]
  simp only [Nat.add_assoc]

/-- The helper's local input starts at the first required window. -/
def slice (K : Kernel α T) (s : Channel α) (j k : Nat) : α :=
  let p := phase s.r j
  let localInput := fun u => snapshot (T-1) s (newest s.r j + u)
  K (phase p k) (fun lane => localInput (newest p k + lane.val))

/-- A helper starting at any point in its assigned span returns the same
values as serial evaluation for the current channel. It can therefore be
recomputed from the same snapshot using the same deterministic kernel. -/
theorem worker_span (inv : Correct K z x A s) {C n pos stop : Nat}
    (ht : 0 < T) (hp : pos < stop) (hs : stop ≤ C * count s.r n) :
    let m := count s.r n
    let len := spanLen pos stop m
    0 < len ∧ pos+len ≤ stop ∧ pos/m < C ∧
    ∀ k < len, (pos+k)/m = pos/m ∧
      slice K s (pos%m) k = reference K z x (count 0 A + s.produced + (pos+k)%m) := by
  obtain ⟨hl,stopAt,channel,last,enumerate⟩ := split_span hp hs
  have window := slice_window ht hl last
  refine ⟨hl,stopAt,channel,?_⟩
  intro k hk
  obtain ⟨ch,idx⟩ := enumerate k hk
  obtain ⟨input,p,_⟩ := window.2.2.2 k hk
  refine ⟨ch,?_⟩
  rw [idx,← inv.emitted (n:=n) (by omega)]
  simp only [slice, emit, p, input, Nat.add_assoc]

theorem Correct.step (inv : Correct K z x A s) (n : Nat) :
    Correct K z x A (tile K s n) := by
  have pos := split_count (r:=0) (by decide) (A+s.consumed) n
  rw [← inv.exactCount,← inv.cursor] at pos
  have hr : s.r < 160 := inv.cursor ▸ (endpoints (r:=0) (by decide) (A+s.consumed)).2.1
  have safe := (in_place (n:=n) inv.localOrder hr).1
  refine ⟨?_,?_,safe,?_,?_,?_⟩
  · simp only [tile,← Nat.add_assoc]
    exact pos.1.symm
  · simp only [tile,← Nat.add_assoc]
    exact pos.2.symm
  · intro k hk
    simp only [tile]
    rw [(inv.captured (n:=n) (by omega)).1]
    simp only [Nat.add_assoc]
  · intro u lt
    simp only [tile] at lt ⊢
    split
    · rw [inv.emitted (n:=n) (by omega), Nat.add_assoc, Nat.add_sub_of_le (by omega)]
    · exact inv.finished _ (by omega)
  · intro u hu
    simp only [tile] at hu ⊢
    rw [if_neg (by omega)]
    exact inv.untouched _ (by omega)

def run (K : Kernel α T) : Channel α → List Nat → Channel α
  | s, [] => s
  | s, n :: ns => run K (tile K s n) ns

theorem Correct.run (inv : Correct K z x A s) (ns : List Nat) :
    Correct K z x A (Audio48.run K s ns) ∧
      (Audio48.run K s ns).consumed = s.consumed + ns.sum := by
  induction ns generalizing s with
  | nil => exact ⟨inv,rfl⟩
  | cons n ns ih =>
    obtain ⟨ok,len⟩ := ih (inv.step n)
    refine ⟨ok,?_⟩
    rw [Audio48.run,len,List.sum_cons]
    simp only [tile,Nat.add_assoc]

/-- Any call, subdivided into arbitrary tiles including empty ones, agrees
with the whole stream reference and leaves a valid state for the next call. -/
theorem streaming (inv : Correct K z x A s) (ns : List Nat) :
    let a := A+s.consumed
    let final := run K (rebase s (fun u => x (a+u))) ns
    final.produced = count s.r ns.sum ∧
    count 0 a + final.produced = (147*(a+ns.sum)+159)/160 ∧
    final.r = residue 0 (a+ns.sum) ∧
    (∀ j < final.produced, final.plane j = reference K z x (count 0 a+j)) ∧
    (∀ i, final.produced ≤ i → final.plane i = x (a+i)) ∧
    (∀ k < T-1, final.history k = padded z x (T-1) (a+ns.sum+k)) ∧
    Correct K z x a final := by
  obtain ⟨ok,len⟩ := inv.rebase.run ns
  change _ = 0 + ns.sum at len
  rw [Nat.zero_add] at len
  have pos := split_count (r:=0) (by decide) (A+s.consumed) ns.sum
  have out := ok.exactCount
  rw [len] at out
  dsimp only
  refine ⟨?_,out.trans (first_count _),ok.cursor.trans ?_,ok.finished,
    ok.untouched,?_,ok⟩
  · rw [inv.cursor]
    exact Nat.add_left_cancel (out.trans pos.1)
  · rw [len]
  · rw [← len]
    exact ok.history

/-! Compose a list of caller buffers, each processed in an arbitrary list
of tiles. 'Output' observes the emitted prefixes concatenated in time order.
It is a specification and does not require storage in the implementation. -/

structure Output (α : Type) where
  length : Nat
  sample : Nat → α

def render (K : Kernel α T) (z : α) (x : Nat → α) :
    Nat → Channel α → List (List Nat) → Output α
  | _, _, [] => ⟨0,fun _ => z⟩
  | A, s, ns :: calls =>
    let a := A+s.consumed
    let head := Audio48.run K (Audio48.rebase s (fun u => x (a+u))) ns
    let rest := render K z x a head calls
    ⟨head.produced + rest.length,
      fun j => if j < head.produced then head.plane j else rest.sample (j-head.produced)⟩

theorem Correct.render (inv : Correct K z x A s) (calls : List (List Nat)) :
    let a := A+s.consumed
    let out := Audio48.render K z x A s calls
    count 0 a + out.length = count 0 (a+calls.flatten.sum) ∧
    ∀ j < out.length, out.sample j = reference K z x (count 0 a+j) := by
  induction calls generalizing A s with
  | nil => simp [Audio48.render]
  | cons ns calls ih =>
    let a := A+s.consumed
    let head := Audio48.run K (Audio48.rebase s (fun u => x (a+u))) ns
    let rest := Audio48.render K z x a head calls
    obtain ⟨_,total,_,ok,_,_,inv'⟩ := streaming inv ns
    obtain ⟨len,samples⟩ := ih inv'
    have consumed : head.consumed = 0 + ns.sum := (inv.rebase.run ns).2
    rw [Nat.zero_add] at consumed
    have full : count 0 a + head.produced = count 0 (a+ns.sum) :=
      total.trans (first_count _).symm
    change count 0 (a+head.consumed) + rest.length =
      count 0 (a+head.consumed+calls.flatten.sum) at len
    change ∀ j < rest.length,
      rest.sample j = reference K z x (count 0 (a+head.consumed)+j) at samples
    rw [consumed,←full] at len samples
    simp only [Audio48.render,List.flatten_cons,List.sum_append_nat]
    constructor
    · rw [← Nat.add_assoc,← Nat.add_assoc]
      exact len
    · intro j hj
      change j < head.produced + rest.length at hj
      split
      · exact ok _ (by assumption)
      · rename_i h
        change ¬j < head.produced at h
        have sample := samples (j-head.produced) (by omega)
        rw [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at sample
        exact sample

/-- From startup, all choices of callback boundaries and internal tile
boundaries give exactly the same length and samples on a fixed input prefix. -/
theorem arbitrary_calls (K : Kernel α T) (z : α) (x : Nat → α) (calls : List (List Nat)) :
    let out := render K z x 0 (initial z x) calls
    out.length = (147*calls.flatten.sum+159)/160 ∧
    ∀ j < out.length, out.sample j = reference K z x j := by
  have zero : count 0 0 = 0 := by decide
  have h := (initial_correct K z x).render calls
  simp only [initial,Nat.zero_add,zero] at h
  exact ⟨h.1.trans (first_count _),h.2⟩

end Audio48
