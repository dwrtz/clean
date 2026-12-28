
/- The FL, FP and FB declarations above are generated from the production
   parsers by the public unsigned expression binder. Capacities here are
   independent of those in the binding manifests. -/
namespace CLean.Front

def Room (reject : UInt32 → Prop) (cap : Nat) (next : UInt32 → UInt32 := (· + 1)) : Prop :=
  ∀ n, (¬ reject n ↔ n.toNat < cap) ∧ (¬ reject n →
    (next n).toNat = n.toNat + 1 ∧ (next n).toNat ≤ cap ∧
    cap - (next n).toNat < cap - n.toNat)

def Access (reject : UInt32 → UInt32 → Prop) : Prop :=
  ∀ i n, ¬ reject i n ↔ i.toNat < n.toNat

private theorem roomAt (n : UInt32) (small : n.toNat < 2^32-1) :
    Room (fun i => i ≥ n) n.toNat := by
  intro i
  simp only [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_one]
  omega

structure Bounds : Prop where
  spans : Room FL.spans 16
  scalars : Room FL.scalars 16
  copies : Room FL.copies 16
  kernels : Room FL.kernels 32
  vector : Room FL.nodes 127 FL.next
  fields : Room FP.fields 64
  functions : Room FP.functions 32
  statements : Room FP.statements 128
  arena : ∀ i, ¬ FP.outside i ↔ i.toNat < 512
  operator : ∀ i, ¬ FP.badOp i ↔ i.toNat < 15
  inputs : Room FB.inputs 32
  defs : Room FB.defs 128
  terms : Room FB.nodes 128 FB.next
  scalar : Access FL.scalar
  buffer : Access FL.buffer
  lookup : Access FP.unknown
  field : ∀ i n, ¬ FP.field i n ↔ i.toNat < n.toNat

theorem capacity : Bounds := by
  have index : Access (fun i n => i ≥ n) := by
    intro i n
    simp [UInt32.le_iff_toNat_le]
  refine ⟨roomAt 16 (by decide), roomAt 16 (by decide), roomAt 16 (by decide),
    roomAt 32 (by decide), roomAt 127 (by decide), roomAt 64 (by decide),
    roomAt 32 (by decide), roomAt 128 (by decide), ?_, ?_, roomAt 32 (by decide),
    roomAt 128 (by decide), roomAt 128 (by decide), index, index, index, ?_⟩
  · intro i
    exact (roomAt 512 (by decide) i).1
  · intro i
    simp only [FP.badOp, gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat]
    omega
  · intro i n
    simp [FP.field, UInt64.le_iff_toNat_le]

/-- The actual append checks and count updates compose over an arbitrary
    prefix of allocations. A full arena cannot admit another node. -/
inductive Appends (reject : UInt32 → Prop) (next : UInt32 → UInt32) :
    UInt32 → Nat → UInt32 → Prop
  | nil n : Appends reject next n 0 n
  | step {n k m} : Appends reject next n k m → ¬ reject m →
      Appends reject next n (k+1) (next m)

theorem stored {r cap next} (room : Room r cap next) {k n}
    (trace : Appends r next 0 k n) : n.toNat = k ∧ k ≤ cap ∧ (r n ↔ k = cap) := by
  induction trace with
  | nil =>
    simp only [UInt32.toNat_zero, Nat.zero_le, true_and]
    have h := (room 0).1
    rw [UInt32.toNat_zero] at h
    exact ⟨fun hr => by apply Classical.byContradiction; intro ne; exact (h.mpr (by omega)) hr,
      fun eq => by apply Classical.byContradiction; intro hr; have := h.mp hr; omega⟩
  | @step k m _ ok ih =>
    obtain ⟨eq, le, _⟩ := (room m).2 ok
    have h := (room (next m)).1
    exact ⟨by omega, by omega, fun hr => by apply Classical.byContradiction; intro ne; exact (h.mpr (by omega)) hr,
      fun eq => by apply Classical.byContradiction; intro hr; have := h.mp hr; omega⟩

/-- The limit passed to each recursive call is the index of its parent.
    This also covers malformed graphs. Every accepted path lies strictly
    below the initial used count and terminates within that many visits. -/
inductive Visits (reject : UInt32 → UInt32 → Prop) : UInt32 → List UInt32 → Prop
  | nil n : Visits reject n []
  | step {i n ids} : ¬ reject i n → Visits reject i ids → Visits reject n (i::ids)

theorem path {r} (access : Access r) {n ids} (calls : Visits r n ids) :
    ids.length ≤ n.toNat ∧ ∀ i ∈ ids, i.toNat < n.toNat := by
  induction calls with
  | nil => simp
  | @step i n ids valid _ ih =>
    have h := (access i n).mp valid
    refine ⟨by simp; omega, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | e
    · exact e ▸ h
    · exact Nat.lt_trans (ih.2 j e) h

def Rank (reject : UInt32 → Prop) (child : UInt32 → UInt32) (cap : Nat) : Prop :=
  ∀ d, (¬ reject d ↔ d.toNat < cap) ∧ (¬ reject d →
    (child d).toNat = d.toNat + 1 ∧ cap - (child d).toNat < cap - d.toNat)

private theorem rank32 : Rank (fun i => i > 32) (· + 1) 33 := by
  intro i
  simp only [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_add,
    UInt32.toNat_ofNat]
  omega

structure Progress : Prop where
  vector : Rank FL.depth FL.child 33
  procedure : Rank FP.depth FP.child 33
  block : Rank FP.block FP.nested 33
  term : Rank FB.depth FB.child 64
  vectorPath : Access FL.outside
  termPath : Access FB.outside

theorem descent : Progress := by
  have index : Access (fun i n => i ≥ n) := by
    intro i n
    simp [UInt32.le_iff_toNat_le]
  refine ⟨rank32, rank32, rank32, ?_, index, index⟩
  intro d
  have h := roomAt 64 (by decide) d
  exact ⟨h.1, fun ok => ⟨(h.2 ok).1, (h.2 ok).2.2⟩⟩

open Cursor

/-- Both parsers match into a temporary cursor after skipping whitespace.
    Even an exact prefix is rolled back on a failed identifier boundary. -/
def take (s : State) (n : UInt64) (text : Literal n) (boundary : State → Bool) :
    Option (Bool × State) := do
  let (hit, stop) ← matchesAt s n text
  if hit && boundary stop then return (true, stop)
  return (false, s)

theorem token (s : State) (n : UInt64) (text : Literal n) (boundary : State → Bool) :
    let stop := {s with pos := s.pos + n}
    let ok := Fits s n ∧ SameFrom s n text 0 ∧ boundary stop
    (ok ∧ take s n text boundary = some (true, stop) ∧
      s.size.toNat - stop.pos.toNat < s.size.toNat - s.pos.toNat) ∨
    (¬ok ∧ take s n text boundary = some (false, s)) := by
  dsimp only
  rcases match_safe s n text with ⟨miss, h⟩ | ⟨fit, same, sum, h⟩
  · exact Or.inr ⟨fun yes => miss ⟨yes.1, yes.2.1⟩, by simp [take, h]⟩
  · cases b : boundary {s with pos := s.pos + n}
    · exact Or.inr ⟨fun yes => (nomatch yes.2.2), by simp [take, h, b]⟩
    · exact Or.inl ⟨⟨fit, same, rfl⟩, by simp [take, h, b], by unfold Fits at fit; omega⟩

/-- Decimal admission in the binder precedes multiplication. The loop
    parser instead works in UInt64 and rejects after the multiply-add. -/
theorem arithmetic :
    (∀ (x m : UInt64) (d : UInt32), 9 ≤ m.toNat → ¬ FB.digit d →
      (¬ FB.overflow x m d ↔ 10*x.toNat + d.toNat ≤ m.toNat) ∧
      (¬ FB.overflow x m d → (FB.push x d).toNat = 10*x.toNat + d.toNat)) ∧
    (∀ x d : UInt64, x.toNat < 2^32 → d.toNat < 10 →
      (¬ FL.overflow (Scalar.cl_push x d) ↔ 10*x.toNat + d.toNat < 2^32) ∧
      (¬ FL.overflow (Scalar.cl_push x d) →
        (Scalar.cl_push x d).toUInt32.toNat = 10*x.toNat + d.toNat)) := by
  constructor
  · intro x m d hm hd
    simp only [FB.digit, gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat] at hd
    have h : d.toUInt64 ≤ m := by
      rw [UInt64.le_iff_toNat_le, UInt32.toNat_toUInt64]
      omega
    have guard : ¬ FB.overflow x m d ↔ 10*x.toNat + d.toNat ≤ m.toNat := by
      simp only [FB.overflow, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
        UInt64.toNat_sub_of_le _ _ h, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      rw [show 10 % 2^64 = 10 by decide]
      omega
    refine ⟨guard, ?_⟩
    intro ok
    have bound := guard.mp ok
    have := m.toNat_lt
    simp only [FB.push, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat,
      UInt32.toNat_toUInt64]
    omega
  · intro x d hx hd
    have fits := (Scalar.cl_fits_spec x d hd).mpr (by omega)
    have step := Scalar.cl_push_spec x d hd fits
    simp only [FL.overflow, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64,
      UInt32.toNat_ofNat, UInt64.toNat_toUInt32, step]
    omega

/-- Type codes for arithmetic subexpressions. Code zero is a nonnegative
    unsuffixed literal. The parser excludes signed/signed arithmetic,
    nested predicates and zero divisors before using these rules. -/
def common (a b : UInt32) : UInt32 :=
  let _ : Decidable (FB.wider a b) := by unfold FB.wider; infer_instance
  if FB.wider a b then FB.takeLeft a else FB.takeRight b

def widest (a b : UInt32) := if a ≤ b then b else a

theorem promotion (a b) : common a b = widest a b := by
  simp only [common, FB.wider, FB.takeLeft, FB.takeRight, widest, gt_iff_lt,
    UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
  split <;> split <;> first | rfl | omega

inductive Op where | add | sub | mul | div | rem

def modulus (w : UInt32) : Nat := if w = 64 then 2^64 else 2^32

def narrow (w : UInt32) (v : Nat) := v % modulus w

def Op.apply (w : UInt32) (a b : Nat) : Op → Nat
  | .add => narrow w (a + b)
  | .sub => narrow w (a + modulus w - b)
  | .mul => narrow w (a * b)
  | .div => a / b
  | .rem => a % b

inductive Expr where
  | atom (width : UInt32) (value : Nat)
  | cast (width : UInt32) (operand : Expr)
  | binary (op : Op) (a b : Expr)

/-- Mathematical C interpretation. First evaluate a subtree at its
    inherent width, then convert each operand for its parent. -/
def Expr.width : Expr → UInt32
  | .atom w _ | .cast w _ => w
  | .binary _ a b => widest a.width b.width

def Expr.c : Expr → Nat
  | .atom w v => if w = 0 then v else narrow w v
  | .cast w x => narrow w x.c
  | .binary op a b =>
      let w := widest a.width b.width
      op.apply w (narrow w a.c) (narrow w b.c)

/-- In the opposite direction the emitter passes the required type down
    the tree. Casts choose their operand's destination and binary nodes
    first compute a common width. Redundant same-width casts are implicit. -/
def Expr.infer : Expr → UInt32
  | .atom w _ | .cast w _ => w
  | .binary _ a b => common a.infer b.infer

def Expr.emit (want : UInt32) : Expr → Nat
  | .atom w v => if w = 0 then narrow want v else narrow want (narrow w v)
  | .cast w x => narrow want (x.emit w)
  | .binary op a b =>
      let w := common a.infer b.infer
      narrow want (op.apply w (a.emit w) (b.emit w))

theorem binding (e : Expr) :
    e.infer = e.width ∧ ∀ w, e.emit w = narrow w e.c := by
  induction e with
  | atom t v =>
    refine ⟨rfl, ?_⟩
    intro w
    by_cases h : t = 0 <;> simp [Expr.emit, Expr.c, h]
  | cast t x ih => exact ⟨rfl, fun w => by simp [Expr.emit, Expr.c, ih.2]⟩
  | binary op a b ha hb =>
    simp [Expr.infer, Expr.width, Expr.emit, Expr.c, ha.1, hb.1, ha.2, hb.2, promotion]

theorem comparison (a b : Expr) (test : Nat → Nat → Prop) :
    let w := common a.infer b.infer
    let u := widest a.width b.width
    test (a.emit w) (b.emit w) ↔ test (narrow u a.c) (narrow u b.c) := by
  simp [(binding a).1, (binding b).1, (binding a).2, (binding b).2, promotion]

end CLean.Front
