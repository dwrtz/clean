import Validate

/-!
Typed C17 arithmetic for CLean's pure scalar expressions. Both unsigned
ranks have 64 value bits. An int can occur only as a comparison result.
The checker visits both conditional arms. Execution visits just one.
-/
namespace CLean.CScalar

inductive Rank
  | ulong | ullong
  deriving Repr, DecidableEq

/-- After integer promotion, operands of the same signedness convert
    to the higher rank, even when their widths are equal. -/
def usual : Rank → Rank → Rank
  | .ulong, .ulong => .ulong
  | _, _ => .ullong

inductive Ty
  | word (rank : Rank)
  | int
  deriving Repr, DecidableEq

structure Value where
  ty : Ty
  n : Nat
  deriving Repr, DecidableEq

def Valid (v : Value) : Prop :=
  match v.ty with
  | .word _ => v.n < 2^64
  | .int => v.n = 0 ∨ v.n = 1

def result (comparison : Bool) (rank : Rank) := if comparison then Ty.int else Ty.word rank

/-- Static constraints of the emitted grammar. The check includes literal
    ranges, argument scope, comparison use and the two conditional arms. -/
def check (abi : Rank) (arity : Nat) : Expr → Option Ty
  | .lit n => if n < 2^64 then some (.word .ullong) else none
  | .arg i => if i < arity then some (.word abi) else none
  | .bin op x y => do
    let .word a ← check abi arity x | none
    let .word b ← check abi arity y | none
    return result op.test (usual a b)
  | .ite g x y => do
    let .int ← check abi arity g | none
    let .word a ← check abi arity x | none
    let .word b ← check abi arity y | none
    return .word (usual a b)

/-- The mathematical operation after conversion of both operands.
    Subtraction adds the modulus before subtracting a value below 2^64. -/
def arithmetic (x y : Nat) : Op → Nat
  | .add => (x + y) % 2^64
  | .sub => (2^64 - y + x) % 2^64
  | .mul => (x * y) % 2^64
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .gt => if y < x then 1 else 0
  | .ge => if y ≤ x then 1 else 0
  | .eq => if x = y then 1 else 0
  | .ne => if x ≠ y then 1 else 0

def convert (r : Rank) (n : Nat) : Value := ⟨.word r, n % 2^64⟩

def binary (op : Op) (a b : Rank) (x y : Nat) : Value :=
  let r := usual a b
  ⟨result op.test r, arithmetic (convert r x).n (convert r y).n op⟩

/-- None means that no defined evaluation is supplied in this fragment.
    Source expressions are pure, so evaluating the binary operands in
    either order has the same result. -/
def run (abi : Rank) (arity : Nat) (ρ : Nat → UInt64) : Expr → Option Value
  | .lit n => if n < 2^64 then some ⟨.word .ullong,n⟩ else none
  | .arg i => if i < arity then some ⟨.word abi,(ρ i).toNat⟩ else none
  | .bin op x y => do
    let ⟨.word a,u⟩ ← run abi arity ρ x | none
    let ⟨.word b,v⟩ ← run abi arity ρ y | none
    return binary op a b u v
  | .ite g x y => do
    let .word a ← check abi arity x | none
    let .word b ← check abi arity y | none
    let ⟨.int,test⟩ ← run abi arity ρ g | none
    let selected ← if test ≠ 0 then run abi arity ρ x else run abi arity ρ y
    return convert (usual a b) selected.n

def call (abi : Rank) (f : Fn) (ρ : Nat → UInt64) : Option Value := do
  let .word _ ← check abi f.params.length f.body | none
  let v ← run abi f.params.length ρ f.body
  return convert abi v.n

theorem arithmetic_exact (op : Op) (x y : UInt64) :
    arithmetic x.toNat y.toNat op = (op.calc x y).toNat := by
  cases op <;> simp only [arithmetic, Op.calc, UInt64.toNat_add,
      UInt64.toNat_sub,UInt64.toNat_mul,UInt64.toNat_and,UInt64.toNat_or,UInt64.toNat_xor,
      gt_iff_lt,ge_iff_le,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj,ne_eq]
  all_goals split <;> rfl

theorem lossless (r : Rank) (x : UInt64) : convert r x.toNat = ⟨.word r,x.toNat⟩ := by
  simp [convert,Nat.mod_eq_of_lt x.toNat_lt]

theorem binary_exact (op : Op) (a b : Rank) (x y : UInt64) :
    binary op a b x.toNat y.toNat =
      ⟨result op.test (usual a b),(op.calc x y).toNat⟩ := by
  simp only [binary,lossless,arithmetic_exact]

/-- Rank of each pair of converted operands, also used for the result
    unless the operation produces int. -/
def rank (abi : Rank) : Expr → Rank
  | .lit _ => .ullong
  | .arg _ => abi
  | .bin _ a b | .ite _ a b => usual (rank abi a) (rank abi b)

def expected (abi : Rank) (e : Expr) := result e.condition (rank abi e)

/-- A single induction checks static constraints and computes the exact
    dynamic result. Its hypotheses do not assume a particular word ABI. -/
theorem agrees (abi : Rank) {k : Nat} (ρ : Nat → UInt64) (e : Expr)
    (h : e.well k = true) :
    check abi k e = some (expected abi e) ∧
    run abi k ρ e = some ⟨expected abi e, (e.eval ρ).toNat⟩ := by
  induction e with
  | lit n =>
    simp only [Expr.well,decide_eq_true_eq] at h
    simp [check,run,h,Expr.eval,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]; rfl
  | arg i =>
    simp only [Expr.well,decide_eq_true_eq] at h
    simp [check,run,h,Expr.eval]; rfl
  | bin op x y ix iy =>
    simp only [Expr.well,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨cx,cy⟩,hx⟩,hy⟩ := h
    obtain ⟨sx,dx⟩ := ix hx
    obtain ⟨sy,dy⟩ := iy hy
    simp only [expected,cx,cy,result,Bool.false_eq_true,if_false] at sx sy dx dy
    simp [check,run,sx,sy,dx,dy,binary_exact,Expr.eval,expected,rank,Expr.condition]
  | ite g x y ig ix iy =>
    simp only [Expr.well,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨cg,cx⟩,cy⟩,hg⟩,hx⟩,hy⟩ := h
    obtain ⟨sg,dg⟩ := ig hg
    obtain ⟨sx,dx⟩ := ix hx
    obtain ⟨sy,dy⟩ := iy hy
    simp only [expected,cx,cy,cg,result,Bool.false_eq_true,if_false,if_true] at sg sx sy dg dx dy
    rw [Expr.eval_branch _ _ _ _ cg]
    have num : (g.eval ρ).toNat = 0 ↔ g.eval ρ = 0 := UInt64.toNat_inj (b := 0)
    by_cases zero : g.eval ρ = 0 <;>
      simp [check,run,sg,sx,sy,dg,dx,dy,expected,rank,Expr.condition,result,num,zero,lossless]

/-- Typed execution is defined, the result lies in its C type and the
    emitted text has precisely the same denotation. -/
structure Defined (abi : Rank) (k : Nat) (ρ : Nat → UInt64) (e : Expr) : Prop where
  typed : check abi k e = some (expected abi e)
  evaluated : run abi k ρ e = some ⟨expected abi e,(e.eval ρ).toNat⟩
  bounded : Valid ⟨expected abi e,(e.eval ρ).toNat⟩
  text : TextEval .c k ρ (render .c e) e.condition (e.eval ρ)

theorem expression (abi : Rank) {k : Nat} (ρ : Nat → UInt64) (e : Expr)
    (h : e.well k = true) : Defined abi k ρ e := by
  obtain ⟨typed,run⟩ := agrees abi ρ e h
  have text := render_correct .c k ρ e h
  refine ⟨typed,run,?_,text⟩
  unfold Valid expected result
  cases b : e.condition
  · exact (e.eval ρ).toNat_lt
  · rw [b] at text
    rcases text.condition_is_bit with zero|one
    · exact Or.inl (congrArg UInt64.toNat zero)
    · exact Or.inr (congrArg UInt64.toNat one)

/-- Includes both arms of every conditional, even the one not evaluated
    for this invocation. -/
inductive Sub (t : Expr) : Expr → Prop where
  | refl : Sub t t
  | left {x y op} : Sub t x → Sub t (.bin op x y)
  | right {x y op} : Sub t y → Sub t (.bin op x y)
  | guard {g x y} : Sub t g → Sub t (.ite g x y)
  | yes {g x y} : Sub t x → Sub t (.ite g x y)
  | no {g x y} : Sub t y → Sub t (.ite g x y)

theorem Sub.well {t e : Expr} {k : Nat} (p : Sub t e) (h : e.well k = true) :
    t.well k = true := by
  induction p with
  | refl => exact h
  | _ =>
    simp only [Expr.well,Bool.and_eq_true] at h
    apply_assumption
    first | exact h.2 | exact h.1.2 | exact h.1.1.2

structure Program (abi : Rank) (fs : List Fn) (src : String) : Prop where
  target : UnitSem .c fs src
  returns : ∀ f ∈ fs, ∀ ρ, call abi f ρ = some ⟨.word abi,(f.body.eval ρ).toNat⟩
  safe : ∀ f ∈ fs, ∀ ρ t, Sub t f.body → Defined abi f.params.length ρ t

private theorem program (abi : Rank) {fs : List Fn} {src : String}
    (ok : unitOK fs = true) (target : UnitSem .c fs src) : Program abi fs src := by
  simp only [unitOK,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨target,?_,?_⟩
  · intro f hf ρ
    obtain ⟨word,well⟩ := ok f hf
    obtain ⟨s,d⟩ := agrees abi ρ _ well
    simp only [expected,word,result,Bool.false_eq_true,if_false] at s d
    simp [call,s,d,lossless]
  · intro f hf ρ t sub
    exact expression abi ρ t (sub.well (ok f hf).2)

theorem emitted (abi : Rank) {fs : List Fn} (ok : unitOK fs = true) :
    Program abi fs (emitC fs) := program abi ok (emitC_correct fs ok)

theorem accepted (abi : Rank) {src tags ast bytes defs : String} {fs : List Fn}
    (ok : Accepted src tags ast bytes defs fs) :
    Program abi fs bytes := by
  obtain ⟨_,_,parsed⟩ := ok.source
  exact program abi parsed.unitOK ok.c_correct

end CLean.CScalar
