import ScanIR
namespace CLean.Scan

/-- The carry at block entry, one per delay instruction. -/
def carry (p : Bytes) (base : Nat) (seed : UInt8) (x : Expr) :=
  if base = 0 then seed else eval p (base-1) x

/-- SIMD operational semantics. extract-last followed by the low lanes
    implements a one-byte shift. All other primitives act lane-wise. -/
def lane (p : Bytes) (base j : Nat) : Expr → UInt8
  | .load k => p (base+j+k)
  | .lit v => v
  | .bin op a b => op.eval (lane p base j a) (lane p base j b)
  | .pick c a b => if lane p base j c = 0 then lane p base j b else lane p base j a
  | .delay seed x => if j = 0 then carry p base seed x else lane p base (j-1) x

theorem laneExact (p : Bytes) (base j : Nat) (x : Expr) :
    lane p base j x = eval p (base+j) x := by
  induction x generalizing j with
  | load | lit => rfl
  | bin op a b ia ib => simp only [lane, eval, ia, ib]
  | pick c a b ic ia ib => simp only [lane, eval, ic, ia, ib]
  | delay d a ia =>
    cases j with
    | zero => simp [lane, eval, carry]
    | succ j =>
      simp only [lane, eval, ia, Nat.succ_ne_zero, ↓reduceIte]
      rw [if_neg (by omega : base+j.succ ≠ 0), show base+(j.succ-1)=base+j.succ-1 by omega]

theorem carryNext (p : Bytes) (i w : Nat) (pos : 0 < w) (d : UInt8) (x : Expr) :
    lane p i (w-1) x = carry p (i+w) d x := by
  rw [laneExact, carry, if_neg (by omega : i+w ≠ 0), show i+(w-1)=i+w-1 by omega]

private theorem assoc (m : Mode) (x y z : Nat) :
    m.join x (m.join y z) = m.join (m.join x y) z := by
  cases m <;> simp [Mode.join] <;> omega

private theorem unitRight (m : Mode) (x : Nat) (ok : m = .minimum → x ≤ 255) :
    m.join x m.unit = x := by
  cases m <;> simp [Mode.unit, Mode.join] at * <;> omega

def horizontal (m : Mode) (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => m.unit
  | w+1 => m.join (f i) (horizontal m f (i+1) w)

private theorem regroup (m : Mode) (f : Nat → Nat) (i acc w rest : Nat)
    (ok : m = .minimum → acc ≤ 255) :
    fold m f (i+w) (m.join acc (horizontal m f i w)) rest = fold m f i acc (w+rest) := by
  induction w generalizing i acc with
  | zero => simp [horizontal, unitRight _ _ ok]
  | succ w ih =>
    rw [horizontal, assoc, Nat.succ_add, fold, show i+w.succ = i+1+w by omega]
    apply ih
    intro e
    subst m
    exact Nat.le_trans (Nat.min_le_left _ _) (ok rfl)

theorem reductionBound (m : Mode) (f : Nat → Nat) (small : ∀ i, f i ≤ 255)
    (i w : Nat) : horizontal m f i w ≤ 255*w + m.unit := by
  induction w generalizing i with
  | zero => simp [horizontal]
  | succ w ih =>
    have := ih (i+1)
    have := small i
    rw [horizontal]
    cases m <;> simp only [Mode.join, Mode.unit] at * <;> omega

theorem foldBound (m : Mode) (f : Nat → Nat) (small : ∀ i, f i ≤ 255)
    (i acc n : Nat) : fold m f i acc n ≤ acc + 255*n := by
  induction n generalizing i acc with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold]
    have := ih (i+1) (m.join acc (f i))
    have := small i
    cases m <;> simp only [Mode.join] at * <;> omega

theorem skipBlock (m : Mode) (p : Bytes) (base acc : Nat) (c x : Expr)
    (neutral : m ≠ .minimum)
    (off : ∀ j < 16, lane p base j c = 0) :
    m.join acc (horizontal m (fun j => (lane p base j (.pick c x (.lit 0))).toNat) 0 16) = acc := by
  have all (w i : Nat) (fit : i+w ≤ 16) :
      horizontal m (fun j => (lane p base j (.pick c x (.lit 0))).toNat) i w = 0 := by
    induction w generalizing i with
    | zero => cases m <;> first | rfl | contradiction
    | succ w ih =>
      rw [horizontal, ih _ (by omega)]
      have := off i (by omega)
      cases m <;> simp [Mode.join, lane, this]
  rw [all _ _ (by decide)]
  cases m <;> simp_all [Mode.join]

def inactive (p : Bytes) (i : Nat) : Expr → Bool
  | .pick c _ (.lit z) =>
    z == 0 && (List.range 16).all fun j => lane p i j c == 0
  | _ => false

/-- Test the vector mask before demanding any selected data. -/
def block (guarded : Bool) (p : Bytes) (o : Output) (i acc : Nat) :=
  if guarded && decide (o.mode ≠ .minimum) && inactive p i o.term then acc
  else o.mode.join acc (horizontal o.mode (fun j => (lane p i j o.term).toNat) 0 16)

theorem blockExact (guarded : Bool) (p : Bytes) (o : Output) (i acc : Nat) :
    block guarded p o i acc =
      o.mode.join acc (horizontal o.mode (fun j => (lane p i j o.term).toNat) 0 16) := by
  rcases o with ⟨m,t⟩
  rw [block]
  split
  · rename_i cond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    obtain ⟨⟨_,neutral⟩,off⟩ := cond
    unfold inactive at off
    split at off
    · rename_i c x z
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at off
      rw [off.1]
      exact (skipBlock _ _ _ _ _ _ neutral off.2).symm
    · contradiction
  · rfl

/-- Eager horizontal reduction on every full block. On a short final
    block, fall through to the scalar loop with the same carries. -/
def execute (vector guarded : Bool) (p : Bytes) (o : Output) (i acc n : Nat) : Nat :=
  if vector && decide (16 ≤ n) then
    execute vector guarded p o (i+16) (block guarded p o i acc) (n-16)
  else fold o.mode (fun j => (eval p j o.term).toNat) i acc n
termination_by n
decreasing_by simp_all; omega

private theorem rebase (m : Mode) (f : Nat → Nat) (i j w : Nat) :
    horizontal m (fun k => f (i+k)) j w = horizontal m f (i+j) w := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih => simp only [horizontal, ih, Nat.add_assoc]

theorem vectorize (v guarded : Bool) (p : Bytes) (o : Output) (i acc n : Nat)
    (ok : o.mode = .minimum → acc ≤ 255) :
    execute v guarded p o i acc n = fold o.mode (fun j => (eval p j o.term).toNat) i acc n := by
  rw [execute]
  split
  · rename_i cond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    rw [blockExact]
    simp only [laneExact]
    let f := fun j => (eval p j o.term).toNat
    have h := rebase o.mode f i 0 16
    simp only [Nat.add_zero] at h
    unfold f at h
    rw [h, vectorize, regroup _ _ _ _ _ _ ok, show 16+(n-16)=n by omega]
    intro m
    rw [m]
    exact Nat.le_trans (Nat.min_le_left _ _) (ok m)
  · rfl
termination_by n
decreasing_by simp_all; omega

theorem safeValue (o : Output) (p : Bytes) (n : Nat) (live : n < 2^56) :
    o.value p n < 2^64 := by
  have h := foldBound o.mode (fun j => (eval p j o.term).toNat)
    (fun j => by dsimp; have := (eval p j o.term).toNat_lt; omega) 0 o.mode.unit n
  have : o.mode.unit ≤ 255 := by cases o.mode <;> decide
  unfold Output.value
  omega

def runPass (p : Bytes) (n : Nat) (b : Pass) :=
  b.outputs.map fun o => execute b.vector b.guard.isSome p o 0 o.mode.unit n

def run (prog : Program) (p : Bytes) (n : Nat) := prog.flatMap (runPass p n)

theorem schedule (prog : Program) (p : Bytes) (n : Nat) :
    run prog p n = (decode prog).map (Output.value p n) := by
  have same (b : Pass) : runPass p n b = b.outputs.map (Output.value p n) := by
    apply List.map_congr_left
    intro o _
    apply vectorize
    intro e
    rw [e]
    decide
  induction prog with
  | nil => rfl
  | cons b rest ih =>
    simp only [run, decode, List.flatMap_cons, List.map_append, same] at *
    rw [ih]

/-- Fusing passes, deleting dead computations or sharing registers is
    permitted precisely when the ordered expanded sinks are preserved. -/
theorem restructure {a b : Program} (eq : decode a = decode b) (p : Bytes) (n : Nat) :
    run a p n = run b p n := by rw [schedule, schedule, eq]

end CLean.Scan

namespace CLean.Scan

/-- Checking the prefix boundary prevents a skipped suffix from dropping
    even one history update. -/
theorem noLostCarry (b : Pass) (g : Nat) (guard : b.guard = some g) (safe : b.guardOK)
    (d : UInt8) (r : Nat) : Inst.delay d r ∉ b.code.drop (g+1) := by
  simp [Pass.guardOK, guard] at safe
  intro h
  have bad := safe.1.2 _ h
  contradiction

/- An independent register evaluator. Each register denotes the signal at
   that point of the pass. Delay consumes the preceding time sample. -/
def signal (p : Bytes) (e : Expr) : Bytes := fun i => eval p i e

def getSignal (env : List Bytes) (i : Nat) : Bytes := env[i]?.getD (fun _ => 0)

def Inst.signal (p : Bytes) (env : List Bytes) : Inst → Bytes
  | .load k => fun i => p (i+k)
  | .lit b => fun _ => b
  | .bin op a b => fun i => op.eval (getSignal env a i) (getSignal env b i)
  | .pick c a b => fun i => if getSignal env c i = 0 then getSignal env b i else getSignal env a i
  | .delay d a => fun i => if i = 0 then d else getSignal env a (i-1)

def wires (p : Bytes) (env : List Bytes) : List Inst → List Bytes
  | [] => env
  | x::xs => wires p (env ++ [x.signal p env]) xs

theorem lookup (p : Bytes) (env : List Expr) (i : Nat) :
    getSignal (env.map (signal p)) i = signal p (node env i) := by
  simp only [getSignal, node, List.getElem?_map]
  cases env[i]? <;> rfl

theorem sharing (p : Bytes) (env : List Expr) (xs : List Inst) :
    wires p (env.map (signal p)) xs = (expand env xs).map (signal p) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have same : x.signal p (env.map (signal p)) = signal p (x.expand env) := by
      cases x <;> funext i <;> simp [Inst.signal, Inst.expand, lookup, signal, eval]
    rw [wires, expand, same, ← ih, List.map_append, List.map_singleton]

end CLean.Scan
