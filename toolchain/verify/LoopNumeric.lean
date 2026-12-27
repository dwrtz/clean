import LoopSource

/-!
One arithmetic assignment per iteration, with any number of reads from
borrowed buffers or the current destination. Project each read separately
onto the proved Loop model for bounds and inter-iteration separation.
-/
namespace CLean.Vector
open Loop

inductive Op where
  | add | sub | mul
  deriving Repr, DecidableEq

/-- Operations are deliberately unconstrained. In particular no algebraic
    identity, reassociation or fused multiply-add is assumed for floats. -/
structure Ops (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

def u32 : Ops UInt32 := ⟨(· + ·), (· - ·), (· * ·)⟩
def u64 : Ops UInt64 := ⟨(· + ·), (· - ·), (· * ·)⟩
def f32 : Ops Float32 := ⟨(· + ·), (· - ·), (· * ·)⟩

variable {α : Type}

def Op.apply (ops : Ops α) : Op → α → α → α
  | .add => ops.add
  | .sub => ops.sub
  | .mul => ops.mul

inductive Expr where
  | scalar (index : Nat)
  | load (a : Access)
  | group (e : Expr)
  | bin (op : Op) (l r : Expr)
  deriving Repr, DecidableEq

/-- The printed tree must be exactly the tree C parses. Only explicit
    parentheses allow a lower precedence child or a right child of the
    same precedence. This also rules out reassociating a*b*c. -/
def Expr.valid (arity minPrec : Nat) : Expr → Bool
  | .scalar j => decide (j < arity)
  | .load _ => true
  | .group e => e.valid arity 1
  | .bin op l r =>
    let prec := if op = .mul then 2 else 1
    decide (minPrec ≤ prec) && l.valid arity prec && r.valid arity (prec+1)

def Expr.reads : Expr → List Access
  | .scalar _ => []
  | .load a => [a]
  | .group e => e.reads
  | .bin _ l r => l.reads ++ r.reads

def Expr.eval (ops : Ops α) (args : Nat → α) (get : Access → α) : Expr → α
  | .scalar j => args j
  | .load a => get a
  | .group e => e.eval ops args get
  | .bin op l r => op.apply ops (l.eval ops args get) (r.eval ops args get)

theorem Expr.eval_eq (ops : Ops α) (args : Nat → α) (f g : Access → α)
    (e : Expr) (he : ∀ a ∈ e.reads, f a = g a) :
    e.eval ops args f = e.eval ops args g := by
  induction e with
  | scalar j => rfl
  | load a => exact he a List.mem_cons_self
  | group e ih => exact ih he
  | bin op l r il ir =>
    rw [eval, eval, il (fun a ha => he a (List.mem_append_left _ ha)),
      ir (fun a ha => he a (List.mem_append_right _ ha))]

structure Kernel where
  ty : Loops.Elem
  limit : Nat
  strideLimit : Nat
  spans : List Span
  arity : Nat
  dst : Access
  update : Option Op
  rhs : Expr
  deriving Repr, DecidableEq

def Kernel.body (k : Kernel) : Expr :=
  match k.update with
  | none => k.rhs
  | some op => .bin op (.load k.dst) k.rhs

def Kernel.project (k : Kernel) (a : Option Access) : Loop.Kernel :=
  ⟨k.limit, k.strideLimit, k.spans, [⟨k.dst, a⟩]⟩

def Kernel.safe (k : Kernel) : Bool :=
  decide (k.ty ≠ .byte) && k.rhs.valid k.arity 1 && (k.project none).safe &&
  k.body.reads.all fun a => (k.project (some a)).safe

def Inputs (k : Kernel) (n stride : Nat) := Loop.Inputs (k.project none) n stride

structure Checked (k : Kernel) : Prop where
  scalarType : k.ty ≠ .byte
  tree : k.rhs.valid k.arity 1 = true
  base : Loop.Checked (k.project none)
  read : ∀ a ∈ k.body.reads, Loop.Checked (k.project (some a))

variable {k : Kernel} {n stride i : Nat} {a : Access}

private theorem checked (h : k.safe = true) : Checked k := by
  simp only [Kernel.safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, (Loop.sound h.1.2).toChecked,
    fun a ha => (Loop.sound (h.2 a ha)).toChecked⟩

theorem Checked.store (h : Checked k) (input : Inputs k n stride) (hi : i < n) :
    ∃ b, k.spans[k.dst.buf]? = some b ∧ b.writable = true ∧ InBounds k.dst b n stride i :=
  h.base.store input (c := ⟨k.dst, none⟩) List.mem_cons_self hi

theorem Checked.load (h : Checked k) (input : Inputs k n stride)
    (ha : a ∈ k.body.reads) (hi : i < n) :
    ∃ b, k.spans[a.buf]? = some b ∧ InBounds a b n stride i :=
  (h.read a ha).load input (c := ⟨k.dst, some a⟩) List.mem_cons_self hi rfl

private theorem Checked.separated (h : Checked k) (input : Inputs k n stride)
    (ha : a ∈ k.body.reads) (same : k.dst.buf = a.buf) {j : Nat} (hj : j < i)
    (hi : i < n) : k.dst.raw j stride < a.raw i stride :=
  (h.read a ha).separated input (c := ⟨k.dst, some a⟩) (d := ⟨k.dst, some a⟩)
    List.mem_cons_self List.mem_cons_self rfl same hj hi

/-- Execute using C unsigned arithmetic and the heap after earlier stores. -/
def step (ops : Ops α) (args : Nat → α) (k : Kernel) (i stride : Nat) (h : Heap α) : Heap α :=
  fun b j => if k.dst.buf = b ∧ k.dst.raw i stride = j then
    k.body.eval ops args (fun a => h a.buf (a.raw i stride)) else h b j

def run (ops : Ops α) (args : Nat → α) (k : Kernel) (n stride : Nat) (initial : Heap α) :
    Heap α :=
  match n with
  | 0 => initial
  | m+1 => step ops args k m stride (run ops args k m stride initial)

/-- The specification uses mathematical subscripts and the *initial* heap. -/
def Kernel.value (k : Kernel) (ops : Ops α) (args : Nat → α) (initial : Heap α)
    (i stride : Nat) : α :=
  k.body.eval ops args (fun a => initial a.buf (a.index i stride))

inductive Reaches (ops : Ops α) (args : Nat → α) (k : Kernel) (n stride : Nat)
    (initial : Heap α) : Nat → UInt32 → Heap α → Prop where
  | start : Reaches ops args k n stride initial 0 0 initial
  | next {m pc h} : Reaches ops args k n stride initial m pc h → pc < UInt32.ofNat n →
      Reaches ops args k n stride initial (m + 1) (pc + 1) (step ops args k pc.toNat stride h)

theorem Reaches.invariant {ops : Ops α} {args : Nat → α} {initial state : Heap α} {m : Nat}
    {pc : UInt32} (trace : Reaches ops args k n stride initial m pc state) :
    pc.toNat = m ∧ m ≤ (UInt32.ofNat n).toNat ∧ state = run ops args k m stride initial := by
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

private theorem Checked.reaches (h : Checked k) (ops : Ops α) (args : Nat → α)
    (initial : Heap α) (input : Inputs k n stride) {m : Nat} (hm : m ≤ n) :
    Reaches ops args k n stride initial m (UInt32.ofNat m) (run ops args k m stride initial) := by
  have hn := Nat.lt_of_le_of_lt input.1 h.base.limits.2.1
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
    have step' := (ih (Nat.le_of_succ_le hm)).next guard
    rw [inc, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show m < 2^32 by omega)] at step'
    exact step'

private theorem run_frame (ops : Ops α) (args : Nat → α) (initial : Heap α)
    {buf idx : Nat} (untouched : ∀ i < n, k.dst.buf = buf → k.dst.raw i stride ≠ idx) :
    run ops args k n stride initial buf idx = initial buf idx := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, step, if_neg (fun eq => untouched n (Nat.lt_succ_self _) eq.1 eq.2)]
    exact ih (fun i hi => untouched i (Nat.lt_succ_of_lt hi))

private theorem Checked.run_value (h : Checked k) (ops : Ops α) (args : Nat → α)
    (initial : Heap α) (input : Inputs k n stride) (hi : i < n) :
    run ops args k n stride initial k.dst.buf (k.dst.index i stride) =
      k.value ops args initial i stride := by
  induction n with
  | zero => contradiction
  | succ m ih =>
    obtain ⟨_, _, _, dst⟩ := h.store input (Nat.lt_succ_self m)
    rw [run, step, dst.exactIndex]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | prev
    · subst i
      rw [if_pos ⟨rfl,rfl⟩]
      apply Expr.eval_eq
      intro a ha
      obtain ⟨_, _, src⟩ := h.load input ha hi
      rw [run_frame ops args initial (fun j hj he =>
        Nat.ne_of_lt (h.separated input ha he hj hi)), src.exactIndex]
    · have diff : k.dst.index m stride ≠ k.dst.index i stride :=
        Nat.ne_of_gt (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right prev dst.factor.1) _)
      rw [if_neg (fun eq => diff eq.2)]
      exact ih ⟨Nat.le_of_succ_le input.1, input.2⟩ prev

structure Correct (k : Kernel) extends Checked k where
  terminates : ∀ {α : Type} (ops : Ops α) (args : Nat → α) (initial : Heap α)
    {n stride : Nat}, Inputs k n stride →
    Reaches ops args k n stride initial n (UInt32.ofNat n) (run ops args k n stride initial) ∧
    (UInt32.ofNat n).toNat = n
  exit : ∀ {α : Type} {ops : Ops α} {args : Nat → α} {initial state : Heap α}
    {n stride m : Nat} {pc : UInt32},
    Inputs k n stride → Reaches ops args k n stride initial m pc state → ¬pc < UInt32.ofNat n →
    m = n ∧ state = run ops args k n stride initial
  value : ∀ {α : Type} (ops : Ops α) (args : Nat → α) (initial : Heap α)
    {n stride i : Nat}, Inputs k n stride → i < n →
    run ops args k n stride initial k.dst.buf (k.dst.index i stride) =
      k.value ops args initial i stride
  frame : ∀ {α : Type} (ops : Ops α) (args : Nat → α) (initial : Heap α)
    {n stride buf idx : Nat}, Inputs k n stride →
    (∀ i < n, k.dst.buf = buf → k.dst.index i stride ≠ idx) →
    run ops args k n stride initial buf idx = initial buf idx

theorem sound (h : k.safe = true) : Correct k := by
  have checks := checked h
  refine ⟨checks, ?_, ?_, fun ops args initial => checks.run_value ops args initial, ?_⟩
  · intro α ops args initial n stride input
    have hn := Nat.lt_of_le_of_lt input.1 checks.base.limits.2.1
    exact ⟨checks.reaches ops args initial input (Nat.le_refl _),
      UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt hn)⟩
  · intro α ops args initial state n stride m pc input trace stop
    obtain ⟨count, limit, heap⟩ := trace.invariant
    rw [UInt32.lt_iff_toNat_lt] at stop
    have hn := Nat.lt_of_le_of_lt input.1 checks.base.limits.2.1
    have exactN := UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt hn)
    have eq : m = n := by omega
    exact ⟨eq, eq ▸ heap⟩
  · intro α ops args initial n stride buf idx input untouched
    apply run_frame
    intro i hi eq
    obtain ⟨_, _, _, dst⟩ := checks.store input hi
    rw [dst.exactIndex]
    exact untouched i hi eq


/-! Strip-mining. In a full batch every lane reads the same input snapshot.
The stores may overwrite that snapshot's locations. The scalar tail instead
reads the state after each store. Group scheduling uses mathematical counts. -/

def batch (ops : Ops α) (args : Nat → α) (k : Kernel) (stride start : Nat)
    (snapshot : Heap α) : Nat → Heap α
  | 0 => snapshot
  | len+1 =>
    let prior := batch ops args k stride start snapshot len
    let i := start + len
    fun b j => if k.dst.buf = b ∧ k.dst.raw i stride = j then
      k.body.eval ops args (fun a => snapshot a.buf (a.raw i stride)) else prior b j

def batches (ops : Ops α) (args : Nat → α) (k : Kernel) (stride width : Nat)
    (initial : Heap α) : Nat → Heap α
  | 0 => initial
  | count+1 =>
    batch ops args k stride (width * count) (batches ops args k stride width initial count) width

def scalarTail (ops : Ops α) (args : Nat → α) (k : Kernel) (stride start : Nat)
    (initial : Heap α) : Nat → Heap α
  | 0 => initial
  | len+1 =>
    step ops args k (start + len) stride (scalarTail ops args k stride start initial len)

def vectorized (ops : Ops α) (args : Nat → α) (k : Kernel) (n stride width : Nat)
    (initial : Heap α) : Heap α :=
  if width = 0 then initial else
  let count := n / width
  let full := batches ops args k stride width initial count
  scalarTail ops args k stride (width * count) full (n % width)

private theorem Checked.batch_eq (h : Checked k) (ops : Ops α) (args : Nat → α)
    (initial : Heap α) (input : Inputs k n stride) {start len : Nat}
    (bound : start + len ≤ n) :
    batch ops args k stride start (run ops args k start stride initial) len =
      run ops args k (start + len) stride initial := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [batch, ih (by omega), Nat.add_succ, run]
    unfold step
    have hi : start + len < n := bound
    have agree : ∀ a ∈ k.body.reads,
        run ops args k start stride initial a.buf (a.raw (start + len) stride) =
        run ops args k (start + len) stride initial a.buf (a.raw (start + len) stride) := by
      intro a ha
      rw [run_frame ops args initial (fun j hj he =>
        Nat.ne_of_lt (h.separated input ha he (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)) hi)),
        run_frame ops args initial (fun j hj he => Nat.ne_of_lt (h.separated input ha he hj hi))]
    funext b j
    dsimp only
    split
    · exact Expr.eval_eq ops args _ _ _ agree
    · rfl

private theorem Checked.batches_eq (h : Checked k) (ops : Ops α) (args : Nat → α)
    (initial : Heap α) (input : Inputs k n stride) {count width : Nat}
    (bound : width * count ≤ n) :
    batches ops args k stride width initial count = run ops args k (width * count) stride initial := by
  induction count with
  | zero => simp [batches, run]
  | succ count ih =>
    rw [Nat.mul_succ] at bound
    rw [batches, ih (by omega), Nat.mul_succ]
    exact h.batch_eq ops args initial input bound

/-- Safety for every lane of a complete batch and of the final short tail.
    The block number of the tail is exactly n / width. -/
theorem Checked.lane (h : Checked k) (input : Inputs k n stride) {width block lane : Nat}
    (hw : 0 < width) (hb : block ≤ n / width)
    (hl : lane < if block = n / width then n % width else width) :
    let j := width * block + lane
    lane < width ∧ j < n ∧ j < 2^32 ∧
    (∃ b, k.spans[k.dst.buf]? = some b ∧ b.writable = true ∧ InBounds k.dst b n stride j) ∧
    ∀ a ∈ k.body.reads, ∃ b, k.spans[a.buf]? = some b ∧ InBounds a b n stride j := by
  have rem := Nat.mod_lt n hw
  have hi : width * block + lane < n := by
    have eq := Nat.div_add_mod n width
    split at hl
    · next he => rw [he]; omega
    · next he =>
        have m := Nat.mul_le_mul_left width (show block + 1 ≤ n / width by omega)
        rw [Nat.mul_succ] at m
        omega
  exact ⟨by split at hl <;> omega, hi, Nat.lt_trans hi (Nat.lt_of_le_of_lt input.1 h.base.limits.2.1),
    h.store input hi, fun _ ha => h.load input ha hi⟩

/-- Replacing scalar execution by simultaneous reads in each complete
    positive-width batch followed by the scalar remainder preserves the
    entire heap, including in-place updates and all untouched cells. -/
theorem Correct.vectorize (h : Correct k) (ops : Ops α) (args : Nat → α)
    (initial : Heap α) (input : Inputs k n stride) {width : Nat} (hw : 0 < width) :
    vectorized ops args k n stride width initial = run ops args k n stride initial := by
  have tail (start len : Nat) :
      scalarTail ops args k stride start (run ops args k start stride initial) len =
      run ops args k (start + len) stride initial := by
    induction len with
    | zero => rfl
    | succ len ih => rw [scalarTail, ih, Nat.add_succ, run]
  have bound : width * (n / width) ≤ n := Nat.mul_div_le n width
  unfold vectorized
  rw [if_neg (Nat.ne_of_gt hw)]
  dsimp only
  rw [h.batches_eq ops args initial input bound, tail, Nat.div_add_mod]
end CLean.Vector

namespace CLean.Vectors
open Vector

structure Function where
  name : String
  count : String
  strideName : String
  index : String
  names : List String
  scalars : List String
  kernel : Kernel
  deriving Repr, DecidableEq

def Function.layout (f : Function) : Loops.Function :=
  ⟨f.name, f.kernel.ty, f.count, f.strideName, f.index, f.names, f.kernel.project none⟩

def Function.valid (f : Function) : Bool :=
  let ids := [f.name, f.count, f.index, f.strideName] ++ f.names ++ f.scalars
  f.layout.valid && f.scalars.all Loops.ident && decide ids.Nodup &&
  f.scalars.length == f.kernel.arity && decide (f.kernel.arity ≤ 16) && f.kernel.safe

def symbol : Vector.Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def Function.expr (f : Function) : Vector.Expr → String
  | .load a => f.layout.subscript a
  | .scalar j => f.scalars[j]?.getD ""
  | .group e => "(" ++ f.expr e ++ ")"
  | .bin op l r => f.expr l ++ " " ++ symbol op ++ " " ++ f.expr r

def Function.render (f : Function) : String :=
  let k := f.kernel
  let buffers := f.names.zip k.spans
  let stride := if f.strideName.isEmpty then "" else
    " stride " ++ f.strideName ++ " " ++ toString k.strideLimit ++ ";"
  let spans := buffers.map fun (name, b) =>
    "    span " ++ name ++ " " ++ f.layout.factor b.step ++ " " ++ toString b.width ++ ";\n"
  let params := buffers.map fun (name, b) =>
    (if b.writable then "" else "const ") ++ k.ty.c ++ " *restrict " ++ name
  let scalarDecls := f.scalars.map (fun name => "    scalar " ++ name ++ ";\n")
  let args := params ++ f.scalars.map (fun name => k.ty.c ++ " " ++ name) ++
    ["unsigned " ++ f.count] ++
    if f.strideName.isEmpty then [] else ["unsigned " ++ f.strideName]
  let update := (k.update.map symbol).getD "" ++ "="
  "/*@ vector; count " ++ f.count ++ " " ++ toString k.limit ++ ";" ++ stride ++ "\n" ++
    String.join spans ++ String.join scalarDecls ++ "*/\nstatic inline void " ++ f.name ++ "(" ++
    String.intercalate ", " args ++ ") {\n    for (unsigned " ++ f.index ++
    " = 0; " ++ f.index ++ " < " ++ f.count ++ "; ++" ++ f.index ++ ") {\n" ++
    "        " ++ f.layout.subscript k.dst ++ " " ++ update ++ " " ++ f.expr k.rhs ++
    ";\n    }\n}\n"

def render (fs : List Function) : String :=
  header ++ "\n" ++ String.intercalate "\n" (fs.map Function.render)

def valid (fs : List Function) : Bool :=
  !fs.isEmpty && decide (fs.length ≤ 32 ∧ (fs.map Function.name).Nodup) &&
  fs.all Function.valid

structure Certified (src emitted : String) (fs : List Function) : Prop where
  exactHeader : header.toList.isPrefixOf src.toList = true
  replay : Loops.words src = Loops.words emitted
  output : emitted = render fs
  bounded : valid fs = true
  correct : ∀ f ∈ fs, Correct f.kernel

theorem certify {src emitted : String} {fs} (headOK : header.toList.isPrefixOf src.toList = true)
    (replay : Loops.words src = Loops.words emitted) (rendered : emitted = render fs)
    (ok : valid fs = true) : Certified src emitted fs := by
  refine ⟨headOK, replay, rendered, ok, ?_⟩
  intro f hf
  have all := (Bool.and_eq_true_iff.mp ok).2
  have good := List.all_eq_true.mp all f hf
  exact sound (Bool.and_eq_true_iff.mp good).2

end CLean.Vectors
