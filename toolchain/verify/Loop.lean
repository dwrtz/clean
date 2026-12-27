import Std

/-!
Checked counted loops over distinct borrowed buffers. Each writable buffer has
one assignment in the loop body. All reads use read-only buffers or the same
buffer as the current write. The latter form permits in-place compaction.
-/
namespace CLean.Loop

inductive Factor where
  | fixed (k : Nat)
  | stride
  deriving Repr, DecidableEq, BEq

structure Span where
  step : Factor
  width : Nat
  writable : Bool
  deriving Repr, DecidableEq, BEq

structure Access where
  buf : Nat
  step : Factor
  lane : Nat
  deriving Repr, DecidableEq, BEq

structure Copy where
  dst : Access
  src : Option Access
  deriving Repr, DecidableEq, BEq

structure Kernel where
  limit : Nat
  strideLimit : Nat
  spans : List Span
  body : List Copy
  deriving Repr, DecidableEq, BEq

def Factor.value (stride : Nat) : Factor → Nat
  | .fixed k => k
  | .stride => stride

def Access.index (a : Access) (i stride : Nat) : Nat := i * a.step.value stride + a.lane

def Span.length (b : Span) (n stride : Nat) : Nat :=
  if n = 0 then 0 else (n - 1) * b.step.value stride + b.width

def Inputs (k : Kernel) (n stride : Nat) : Prop :=
  n ≤ k.limit ∧ 0 < stride ∧ stride ≤ k.strideLimit

def Span.Good (b : Span) (limit strideLimit : Nat) : Prop :=
  0 < b.width ∧ b.width ≤ b.step.value 1 ∧ b.step.value strideLimit < 2^32 ∧
  b.length limit strideLimit ≤ 2^32

instance (b : Span) (limit strideLimit : Nat) : Decidable (b.Good limit strideLimit) := by
  unfold Span.Good
  infer_instance

def Access.Fits (a : Access) (b : Span) : Prop :=
  a.step = b.step ∧ a.lane < b.width

instance (a : Access) (b : Span) : Decidable (a.Fits b) := by
  unfold Access.Fits
  infer_instance

def Access.Writes (a : Access) (b : Span) : Prop :=
  b.writable = true ∧ (a.Fits b ∨ (a.step = .fixed 1 ∧ a.lane = 0))

instance (a : Access) (b : Span) : Decidable (a.Writes b) := by
  unfold Access.Writes
  infer_instance

def Copy.check (spans : List Span) (c : Copy) : Bool :=
  (spans[c.dst.buf]?).any (fun b => decide (c.dst.Writes b)) &&
  match c.src with
  | none => true
  | some a => (spans[a.buf]?).any (fun b =>
      decide (a.Fits b ∧ (b.writable = false ∨ a.buf = c.dst.buf)))

def Kernel.safe (k : Kernel) : Bool :=
  decide (0 < k.limit ∧ k.limit < 2^32 ∧ 0 < k.strideLimit ∧ k.strideLimit < 2^32) &&
  k.spans.all (fun b => decide (b.Good k.limit k.strideLimit)) &&
  k.body.all (Copy.check k.spans) &&
  decide ((k.body.map (fun c => c.dst.buf)).Nodup) &&
  (List.range k.spans.length).all (fun j =>
    !k.spans[j]?.any Span.writable || k.body.any (fun c => c.dst.buf == j)) &&
  !k.body.isEmpty

/-- Unsigned C arithmetic for an array subscript. -/
def Access.raw (a : Access) (i stride : Nat) : Nat :=
  (UInt32.ofNat i * UInt32.ofNat (a.step.value stride) + UInt32.ofNat a.lane).toNat

/-- Different buffer numbers denote disjoint regions. A caller supplies at
least `b.length n stride` live elements for each declared span `b`. -/
abbrev Heap (α : Type) := Nat → Nat → α

variable {α : Type}

/-- The specification uses the original input and mathematical subscripts. -/
def Copy.value (c : Copy) (zero : α) (initial : Heap α) (i stride : Nat) : α :=
  match c.src with
  | none => zero
  | some a => initial a.buf (a.index i stride)

/-- Execution uses the current heap, including every preceding store. -/
def Copy.read (c : Copy) (zero : α) (h : Heap α) (i stride : Nat) : α :=
  match c.src with
  | none => zero
  | some a => h a.buf (a.raw i stride)

def Copy.write (c : Copy) (zero : α) (h : Heap α) (i stride : Nat) : Heap α :=
  fun buf idx =>
    if c.dst.buf = buf ∧ c.dst.raw i stride = idx then c.read zero h i stride else h buf idx

def exec (zero : α) (i stride : Nat) : List Copy → Heap α → Heap α
  | [], h => h
  | c :: cs, h => exec zero i stride cs (c.write zero h i stride)

def run (zero : α) (k : Kernel) (n stride : Nat) (initial : Heap α) : Heap α :=
  match n with
  | 0 => initial
  | m + 1 => exec zero m stride k.body (run zero k m stride initial)

/-- Reachability via the actual guard and 32-bit increment. The last
three arguments are the number of completed iterations, counter and heap. -/
inductive Reaches (zero : α) (k : Kernel) (n stride : Nat) (initial : Heap α) :
    Nat → UInt32 → Heap α → Prop where
  | start : Reaches zero k n stride initial 0 0 initial
  | next {m pc h} : Reaches zero k n stride initial m pc h → pc < UInt32.ofNat n →
      Reaches zero k n stride initial (m + 1) (pc + 1) (exec zero pc.toNat stride k.body h)

structure Checked (k : Kernel) : Prop where
  limits : 0 < k.limit ∧ k.limit < 2^32 ∧ 0 < k.strideLimit ∧ k.strideLimit < 2^32
  span : ∀ b ∈ k.spans, b.Good k.limit k.strideLimit
  dst : ∀ c ∈ k.body, ∃ b, k.spans[c.dst.buf]? = some b ∧ c.dst.Writes b
  src : ∀ c ∈ k.body, ∀ a, c.src = some a →
    ∃ b, k.spans[a.buf]? = some b ∧ a.Fits b ∧ (b.writable = false ∨ a.buf = c.dst.buf)
  unique : (k.body.map (fun c => c.dst.buf)).Nodup
  written : ∀ j b, k.spans[j]? = some b → b.writable = true → ∃ c ∈ k.body, c.dst.buf = j
  nonempty : k.body ≠ []

variable {k : Kernel} {n stride i : Nat} {a : Access} {b : Span} {c : Copy}

/-- On every reachable prefix the machine counter equals its iteration
count. In particular no increment wraps, even if the limit is UINT32_MAX. -/
theorem Reaches.invariant {zero : α} {initial state : Heap α} {m : Nat} {pc : UInt32}
    (trace : Reaches zero k n stride initial m pc state) :
    pc.toNat = m ∧ m ≤ (UInt32.ofNat n).toNat ∧ state = run zero k m stride initial := by
  induction trace with
  | start => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | @next m pc h _ guard ih =>
    obtain ⟨count, _, heap⟩ := ih
    have lt := UInt32.lt_iff_toNat_lt.mp guard
    have word := UInt32.toNat_lt (UInt32.ofNat n)
    refine ⟨?_, by omega, ?_⟩
    · rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (show pc.toNat + 1 < 2^32 by omega),
        count]
    · rw [heap, count]
      rfl

private theorem checked (h : k.safe = true) : Checked k := by
  simp only [Kernel.safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨limits, spans⟩, assignments⟩, unique⟩, written⟩, nonempty⟩ := h
  refine ⟨limits, spans, ?_, ?_, unique, ?_, nonempty⟩
  · intro c hc
    have hd := (Bool.and_eq_true _ _ |>.mp (assignments c hc)).1
    simpa only [Option.any_eq_true, decide_eq_true_eq] using hd
  · intro c hc a ha
    have hs := (Bool.and_eq_true _ _ |>.mp (assignments c hc)).2
    simpa only [ha, Option.any_eq_true, decide_eq_true_eq] using hs
  · intro j b hj hw
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
    have wr := written j (List.mem_range.mpr lt)
    simpa [hj, hw, List.any_eq_true] using wr

private theorem Factor.mono (f : Factor) {s t : Nat} (h : s ≤ t) :
    f.value s ≤ f.value t := by
  cases f <;> simp [Factor.value, h]

private theorem Checked.width (h : Checked k) (hb : b ∈ k.spans) (hs : 0 < stride) :
    0 < b.width ∧ b.width ≤ b.step.value stride := by
  have g := h.span b hb
  exact ⟨g.1, Nat.le_trans g.2.1 (b.step.mono hs)⟩

theorem Checked.length (h : Checked k) (input : Inputs k n stride) (hb : b ∈ k.spans) :
    b.length n stride ≤ 2^32 := by
  have g := h.span b hb
  apply Nat.le_trans _ g.2.2.2
  have hlim := Nat.ne_of_gt h.limits.1
  simp only [Span.length, if_neg hlim]
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right input.1 1)
      (b.step.mono input.2.2)) _

/-- The operands and intermediate product all fit. A caller only has to
provide the length for this call, even when the static limits are large. -/
structure InBounds (a : Access) (b : Span) (n stride i : Nat) : Prop where
  factor : 0 < a.step.value stride ∧ a.step.value stride < 2^32
  product : i * a.step.value stride < 2^32
  inside : a.index i stride < b.length n stride
  length : b.length n stride ≤ 2^32
  exactIndex : a.raw i stride = a.index i stride

private theorem Checked.bounds (h : Checked k) (input : Inputs k n stride) (hi : i < n)
    (hb : b ∈ k.spans) (ha : a.Fits b ∨ (a.step = .fixed 1 ∧ a.lane = 0)) :
    InBounds a b n stride i := by
  obtain ⟨w, width⟩ := h.width hb input.2.1
  have step : 1 ≤ b.step.value stride := Nat.le_trans w width
  have factor : 0 < a.step.value stride ∧ a.step.value stride < 2^32 := by
    rcases ha with fit | plain
    · rw [fit.1]
      exact ⟨step, Nat.lt_of_le_of_lt (b.step.mono input.2.2) (h.span b hb).2.2.1⟩
    · simp [plain.1, Factor.value]
  have inside : a.index i stride < b.length n stride := by
    rw [Span.length, if_neg (show n ≠ 0 by omega), Access.index]
    have im : i ≤ n - 1 := by omega
    rcases ha with fit | plain
    · rw [fit.1]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ im) fit.2
    · have hi' := Nat.mul_le_mul_left i step
      simp only [Nat.mul_one] at hi'
      rw [plain.1, plain.2, show Factor.value stride (.fixed 1) = 1 from rfl, Nat.mul_one, Nat.add_zero]
      have := Nat.mul_le_mul_right (b.step.value stride) im
      omega
  have len := h.length input hb
  have idx := Nat.lt_of_lt_of_le inside len
  unfold Access.index at idx
  have prod : i * a.step.value stride < 2^32 := by omega
  refine ⟨factor, prod, inside, len, ?_⟩
  have ii := Nat.lt_trans hi (Nat.lt_of_le_of_lt input.1 h.limits.2.1)
  rw [Access.raw, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat',
    UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ii,
    Nat.mod_eq_of_lt factor.2, Nat.mod_eq_of_lt prod,
    Nat.mod_eq_of_lt (show a.lane < 2^32 by omega), Nat.mod_eq_of_lt idx]
  rfl

theorem Checked.store (h : Checked k) (input : Inputs k n stride) (hc : c ∈ k.body)
    (hi : i < n) : ∃ b, k.spans[c.dst.buf]? = some b ∧ b.writable = true ∧
      InBounds c.dst b n stride i := by
  obtain ⟨b, hb, dst⟩ := h.dst c hc
  exact ⟨b, hb, dst.1, h.bounds input hi (List.mem_of_getElem? hb) dst.2⟩

theorem Checked.load (h : Checked k) (input : Inputs k n stride) (hc : c ∈ k.body)
    (hi : i < n) (ha : c.src = some a) :
    ∃ b, k.spans[a.buf]? = some b ∧ InBounds a b n stride i := by
  obtain ⟨b, hb, fit, _⟩ := h.src c hc a ha
  exact ⟨b, hb, h.bounds input hi (List.mem_of_getElem? hb) (.inl fit)⟩

/-- The loop exits after exactly `n` guarded steps, with exact final
counter. No unsigned increment or subscript operation wraps. Every written
cell has the specified initial value, and all other cells are untouched. -/
structure Correct (k : Kernel) extends Checked k where
  terminates : ∀ {α : Type} (zero : α) (initial : Heap α) {n stride : Nat}, Inputs k n stride →
    Reaches zero k n stride initial n (UInt32.ofNat n) (run zero k n stride initial) ∧
    (UInt32.ofNat n).toNat = n
  exit : ∀ {α : Type} {zero : α} {initial state : Heap α} {n stride m : Nat} {pc : UInt32},
    Inputs k n stride → Reaches zero k n stride initial m pc state → ¬pc < UInt32.ofNat n →
    m = n ∧ state = run zero k n stride initial
  value : ∀ {α : Type} (zero : α) (initial : Heap α) {n stride : Nat} {c : Copy} {i : Nat},
    Inputs k n stride → c ∈ k.body → i < n →
    run zero k n stride initial c.dst.buf (c.dst.index i stride) = c.value zero initial i stride
  frame : ∀ {α : Type} (zero : α) (initial : Heap α) {n stride buf idx : Nat},
    Inputs k n stride →
    (∀ c ∈ k.body, ∀ i < n, c.dst.buf = buf → c.dst.index i stride ≠ idx) →
    run zero k n stride initial buf idx = initial buf idx

private theorem Checked.reaches (h : Checked k) (zero : α) (initial : Heap α)
    (input : Inputs k n stride) {m : Nat} (hm : m ≤ n) :
    Reaches zero k n stride initial m (UInt32.ofNat m) (run zero k m stride initial) := by
  have hn := Nat.lt_of_le_of_lt input.1 h.limits.2.1
  induction m with
  | zero => exact .start
  | succ m ih =>
    have guard : UInt32.ofNat m < UInt32.ofNat n := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (show m < 2^32 by omega), Nat.mod_eq_of_lt hn]
      exact hm
    have inc : UInt32.ofNat m + 1 = UInt32.ofNat (m + 1) := by
      rw [← UInt32.toNat_inj, UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (show m < 2^32 by omega), UInt32.toNat_ofNat']
    have step := (ih (Nat.le_of_succ_le hm)).next guard
    rw [inc, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show m < 2^32 by omega)] at step
    exact step

variable {buf idx : Nat} {d : Copy}

private theorem exec_frame (zero : α) (cs : List Copy) (h : Heap α)
    (untouched : ∀ c ∈ cs, c.dst.buf = buf → c.dst.raw i stride ≠ idx) :
    exec zero i stride cs h buf idx = h buf idx := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    rw [exec, ih _ (fun d hd => untouched d (List.mem_cons_of_mem _ hd))]
    exact if_neg (fun eq => untouched c List.mem_cons_self eq.1 eq.2)

private theorem run_frame (zero : α) (initial : Heap α)
    (untouched : ∀ c ∈ k.body, ∀ i < n, c.dst.buf = buf → c.dst.raw i stride ≠ idx) :
    run zero k n stride initial buf idx = initial buf idx := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, exec_frame zero k.body _ (fun c hc => untouched c hc n (Nat.lt_succ_self _))]
    exact ih (fun c hc i hi => untouched c hc i (Nat.lt_succ_of_lt hi))

private theorem same_copy (cs : List Copy)
    (unique : (cs.map (fun c => c.dst.buf)).Nodup)
    (hc : c ∈ cs) (hd : d ∈ cs) (eq : c.dst.buf = d.dst.buf) : c = d := by
  induction cs with
  | nil => contradiction
  | cons e cs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hc with h1 | hc' <;> rcases List.mem_cons.mp hd with h2 | hd'
    · exact h1.trans h2.symm
    · subst c
      exact False.elim (fresh (List.mem_map.mpr ⟨_, hd', eq.symm⟩))
    · subst d
      exact False.elim (fresh (List.mem_map.mpr ⟨_, hc', eq⟩))
    · exact ih nodup hc' hd'

/-- A read that aliases a store belongs to this very assignment. -/
private theorem Checked.alias (h : Checked k) (hc : c ∈ k.body) (hd : d ∈ k.body)
    (ha : c.src = some a) (eq : d.dst.buf = a.buf) : d.dst.buf = c.dst.buf := by
  obtain ⟨b, hb, dst⟩ := h.dst d hd
  obtain ⟨s, hs, _, ro | self⟩ := h.src c hc a ha
  · rw [eq, hs] at hb
    cases Option.some.inj hb
    exact False.elim (Bool.noConfusion (ro.symm.trans dst.1))
  · exact eq.trans self

/-- The current iteration reads this assignment's operand before writing
its destination. Preceding and following assignments target other buffers. -/
private theorem exec_value (zero : α) (h : Heap α) (cs : List Copy)
    (unique : (cs.map (fun c => c.dst.buf)).Nodup)
    (hc : c ∈ cs)
    (isolated : ∀ d ∈ cs, ∀ a, c.src = some a → d.dst.buf = a.buf → d.dst.buf = c.dst.buf) :
    exec zero i stride cs h c.dst.buf (c.dst.raw i stride) = c.read zero h i stride := by
  induction cs generalizing h with
  | nil => contradiction
  | cons d cs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    rw [exec]
    rcases List.mem_cons.mp hc with eq | hc
    · subst d
      rw [exec_frame zero cs _ (fun e he eq => False.elim (fresh (List.mem_map.mpr ⟨e, he, eq⟩)))]
      simp [Copy.write]
    · rw [ih _ nodup hc (fun e he => isolated e (List.mem_cons_of_mem _ he))]
      cases ha : c.src with
      | none => simp [Copy.read, ha]
      | some a =>
        have diff : d.dst.buf ≠ a.buf := fun eq => fresh
          (List.mem_map.mpr ⟨c, hc, (isolated d List.mem_cons_self a ha eq).symm⟩)
        simp [Copy.read, ha, Copy.write, diff]

/-- In-place compaction is safe because the previous stores into this
buffer lie strictly before the current source, including for stride one. -/
private theorem Checked.separated (h : Checked k) (input : Inputs k n stride)
    (hc : c ∈ k.body) (hd : d ∈ k.body) (ha : c.src = some a) (eq : d.dst.buf = a.buf)
    {j : Nat} (hj : j < i) (hi : i < n) : d.dst.raw j stride < a.raw i stride := by
  obtain ⟨_, _, _, store⟩ := h.store input hd (Nat.lt_trans hj hi)
  obtain ⟨_, _, load⟩ := h.load input hc hi ha
  rw [store.exactIndex, load.exactIndex]
  obtain ⟨b, hb, dst⟩ := h.dst d hd
  obtain ⟨s, hs, src, _⟩ := h.src c hc a ha
  rw [eq, hs] at hb
  cases Option.some.inj hb
  obtain ⟨w, width⟩ := h.width (List.mem_of_getElem? hs) input.2.1
  rw [Access.index, Access.index, src.1]
  rcases dst.2 with fit | plain
  · rw [fit.1]
    have earlier := Nat.mul_le_mul_right (b.step.value stride) (show j + 1 ≤ i from hj)
    rw [Nat.succ_mul] at earlier
    have := fit.2
    omega
  · rw [plain.1, plain.2, show Factor.value stride (.fixed 1) = 1 from rfl, Nat.mul_one]
    have next := Nat.mul_le_mul_left i (show 1 ≤ b.step.value stride from Nat.le_trans w width)
    rw [Nat.mul_one] at next
    omega

private theorem Checked.run_value (h : Checked k) (zero : α) (initial : Heap α)
    (input : Inputs k n stride) (hc : c ∈ k.body) (hi : i < n) :
    run zero k n stride initial c.dst.buf (c.dst.index i stride) =
      c.value zero initial i stride := by
  induction n with
  | zero => contradiction
  | succ m ih =>
    rw [run]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | prev
    · subst i
      obtain ⟨_, _, _, dst⟩ := h.store input hc hi
      rw [← dst.exactIndex, exec_value zero _ k.body h.unique hc
        (fun d hd _ => h.alias hc hd)]
      cases ha : c.src with
      | none => simp [Copy.read, Copy.value, ha]
      | some a =>
        obtain ⟨_, _, src⟩ := h.load input hc hi ha
        simp only [Copy.read, Copy.value, ha]
        rw [run_frame zero initial (fun d hd j hj he =>
          Nat.ne_of_lt (h.separated input hc hd ha he hj hi)), src.exactIndex]
    · suffices unchanged : ∀ d ∈ k.body, d.dst.buf = c.dst.buf →
          d.dst.raw m stride ≠ c.dst.index i stride by
        rw [exec_frame zero k.body _ unchanged]
        exact ih ⟨Nat.le_of_succ_le input.1, input.2⟩ prev
      intro d hd eq
      have same := same_copy k.body h.unique hd hc eq
      subst d
      obtain ⟨_, _, _, dst⟩ := h.store input hc (Nat.lt_succ_self _)
      rw [dst.exactIndex, Access.index, Access.index]
      exact Nat.ne_of_gt (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right prev dst.factor.1) _)

theorem sound (h : k.safe = true) : Correct k := by
  have checks := checked h
  refine ⟨checks, ?_, ?_, ?_, ?_⟩
  · intro α zero initial n stride input
    have hn := Nat.lt_of_le_of_lt input.1 checks.limits.2.1
    exact ⟨checks.reaches zero initial input (Nat.le_refl _),
      UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt hn)⟩
  · intro α zero initial state n stride m pc input trace stop
    obtain ⟨count, limit, heap⟩ := trace.invariant
    rw [UInt32.lt_iff_toNat_lt] at stop
    have hn := Nat.lt_of_le_of_lt input.1 checks.limits.2.1
    have exactN := UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt hn)
    have eq : m = n := by omega
    exact ⟨eq, eq ▸ heap⟩
  · intro α zero initial n stride c i input hc hi
    exact checks.run_value zero initial input hc hi
  · intro α zero initial n stride buf idx input untouched
    apply run_frame
    intro c hc i hi eq
    obtain ⟨_, _, _, dst⟩ := checks.store input hc hi
    rw [dst.exactIndex]
    exact untouched c hc i hi eq

end CLean.Loop
