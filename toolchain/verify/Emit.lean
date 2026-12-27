import Syntax

/-!
Semantic checking of both target strings. A word is a 64-bit unsigned value.
A comparison produces a condition, represented in this model by a canonical
bit. It can only occur in the guard of a conditional. Inputs are indexed by
their position in the original signature.

The target grammar below is for the exact, fully parenthesized subset that
CLean emits. It specifies the meaning of target text independently of the
printer. It assumes the standard interpretation of decimal literals and the
listed C and Lean primitives. It does not model preprocessing, elaboration,
the host ABI or the native compiler.
-/
namespace CLean

/-! The source semantics. -/

def Expr.well (arity : Nat) : Expr → Bool
  | .lit n => decide (n < 2^64)
  | .arg i => decide (i < arity)
  | .bin _ a b => !a.condition && !b.condition && a.well arity && b.well arity
  | .ite g a b =>
    g.condition && !a.condition && !b.condition &&
      g.well arity && a.well arity && b.well arity

def unitOK (fs : List Fn) : Bool :=
  fs.all fun f => !f.body.condition && f.body.well f.params.length

def Op.calc (x y : UInt64) : Op → UInt64
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .band => x &&& y
  | .lt => if x < y then 1 else 0
  | .gt => if x > y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .ge => if x ≥ y then 1 else 0
  | .eq => if x = y then 1 else 0
  | .ne => if x ≠ y then 1 else 0

/-- Branches reduce directly to Lean conditionals, even on symbolic words. -/
def Op.pick (x y u v : UInt64) : Op → UInt64
  | .lt => if x < y then u else v
  | .gt => if x > y then u else v
  | .le => if x ≤ y then u else v
  | .ge => if x ≥ y then u else v
  | .eq => if x = y then u else v
  | .ne => if x ≠ y then u else v
  | _ => 0

def Expr.eval (ρ : Nat → UInt64) : Expr → UInt64
  | .lit n => UInt64.ofNat n
  | .arg i => ρ i
  | .bin op x y => op.calc (x.eval ρ) (y.eval ρ)
  | .ite (.bin op l r) x y => op.pick (l.eval ρ) (r.eval ρ) (x.eval ρ) (y.eval ρ)
  | .ite _ _ _ => 0

theorem Expr.eval_branch (ρ : Nat → UInt64) (g x y : Expr) (hg : g.condition = true) :
    (Expr.ite g x y).eval ρ = if g.eval ρ ≠ 0 then x.eval ρ else y.eval ρ := by
  cases g <;> simp [Expr.condition] at hg
  case bin op l r =>
    cases op <;> simp [Op.test] at hg <;> simp [eval, Op.pick, Op.calc] <;> split <;> simp_all

/-! Big-step rules for the output languages. No rule consults a source
operator, syntax tree or printer to determine a target expression's meaning. -/

inductive Target where
  | c | lean
  deriving DecidableEq

inductive BinSem (t : Target) (x y : UInt64) : String → Bool → UInt64 → Prop where
  | add : BinSem t x y "+" false (x + y)
  | sub : BinSem t x y "-" false (x - y)
  | mul : BinSem t x y "*" false (x * y)
  | band : BinSem t x y (if t = .c then "&" else "&&&") false (x &&& y)
  | bor : BinSem t x y (if t = .c then "|" else "|||") false (x ||| y)
  | bxor : BinSem t x y (if t = .c then "^" else "^^^") false (x ^^^ y)
  | lt : BinSem t x y "<" true (if x < y then 1 else 0)
  | gt : BinSem t x y ">" true (if y < x then 1 else 0)
  | le : BinSem t x y (if t = .c then "<=" else "≤") true (if x ≤ y then 1 else 0)
  | ge : BinSem t x y (if t = .c then ">=" else "≥") true (if y ≤ x then 1 else 0)
  | eq : BinSem t x y (if t = .c then "==" else "=") true (if x = y then 1 else 0)
  | ne : BinSem t x y (if t = .c then "!=" else "≠") true (if x ≠ y then 1 else 0)

inductive TextEval (t : Target) (k : Nat) (ρ : Nat → UInt64) :
    String → Bool → UInt64 → Prop where
  | lit (n : Nat) (bound : n < 2^64) :
      TextEval t k ρ (if t = .c then toString n ++ "ULL"
                     else "(" ++ toString n ++ " : UInt64)") false (UInt64.ofNat n)
  | arg (i : Nat) (bound : i < k) :
      TextEval t k ρ ("v" ++ toString i) false (ρ i)
  | bin {sx sy op x y b r} :
      TextEval t k ρ sx false x →
      TextEval t k ρ sy false y →
      BinSem t x y op b r →
      TextEval t k ρ ("(" ++ sx ++ " " ++ op ++ " " ++ sy ++ ")") b r
  | branch {sg sx sy g x y} :
      TextEval t k ρ sg true g →
      TextEval t k ρ sx false x →
      TextEval t k ρ sy false y →
      TextEval t k ρ (if t = .c then "(" ++ sg ++ " ? " ++ sx ++ " : " ++ sy ++ ")"
                     else "(if " ++ sg ++ " then " ++ sx ++ " else " ++ sy ++ ")")
        false (if g = 1 then x else y)

theorem TextEval.condition_is_bit {t k ρ s v} (h : TextEval t k ρ s true v) :
    v = 0 ∨ v = 1 := by
  cases h with
  | bin _ _ op => cases op <;> split <;> simp

/-- A signature contains exactly k consecutive binders starting at index i.
This ties the positional semantics of argument references to actual names. -/
inductive Signature (t : Target) : Nat → Nat → String → Prop where
  | nil (i : Nat) : Signature t i 0 ""
  | cons {i k tail} : Signature t (i+1) k tail →
      Signature t i (k+1)
        ((if t = .c then (if i = 0 then "uint64_t v" else ", uint64_t v") ++ toString i
          else "(v" ++ toString i ++ " : UInt64) ") ++ tail)

inductive Decls (t : Target) : List Fn → String → Prop where
  | nil : Decls t [] ""
  | cons {f : Fn} {fs : List Fn} {params body rest : String} :
      Signature t 0 f.params.length params →
      (∀ ρ, TextEval t f.params.length ρ body false (f.body.eval ρ)) →
      Decls t fs rest →
      Decls t (f :: fs)
        ((if t = .c then
           "uint64_t " ++ f.name ++ "(" ++ params ++ ") { return " ++ body ++ "; }\n"
          else
           "def " ++ f.name ++ " " ++ params ++ ": UInt64 := " ++ body ++ "\n\n") ++ rest)

inductive UnitSem (t : Target) (fs : List Fn) : String → Prop where
  | intro {ds} : Decls t fs ds → UnitSem t fs
      ((if t = .c then "#include <stdint.h>\n"
        else "import Lean\nset_option maxHeartbeats 4000000\n\n") ++ ds)

/-! Independent rendering, checked against the target grammar. -/

def Op.symbol (t : Target) (op : Op) : String :=
  match t, op with
  | .lean, .bor => "|||"
  | .lean, .bxor => "^^^"
  | .lean, .band => "&&&"
  | .lean, .eq => "="
  | .lean, .ne => "≠"
  | .lean, .le => "≤"
  | .lean, .ge => "≥"
  | _, _ => op.c

def render (t : Target) : Expr → String
  | .lit n => match t with
    | .c => toString n ++ "ULL"
    | .lean => "(" ++ toString n ++ " : UInt64)"
  | .arg i => "v" ++ toString i
  | .bin op a b =>
    "(" ++ render t a ++ " " ++ op.symbol t ++ " " ++ render t b ++ ")"
  | .ite g a b => match t with
    | .c => "(" ++ render t g ++ " ? " ++ render t a ++ " : " ++ render t b ++ ")"
    | .lean => "(if " ++ render t g ++ " then " ++ render t a ++ " else " ++ render t b ++ ")"

def binder (t : Target) (i : Nat) : String :=
  match t with
  | .c => (if i = 0 then "" else ", ") ++ "uint64_t v" ++ toString i
  | .lean => "(v" ++ toString i ++ " : UInt64) "

def binders (t : Target) (k : Nat) : String := String.join ((List.range k).map (binder t))

def renderDecl (t : Target) (f : Fn) : String :=
  let params := binders t f.params.length
  let body := render t f.body
  match t with
  | .c => "uint64_t " ++ f.name ++ "(" ++ params ++ ") { return " ++ body ++ "; }\n"
  | .lean => "def " ++ f.name ++ " " ++ params ++ ": UInt64 := " ++ body ++ "\n\n"

def emitC (fs : List Fn) : String :=
  "#include <stdint.h>\n" ++ String.join (fs.map (renderDecl .c))

def emitLean (fs : List Fn) : String :=
  "import Lean\nset_option maxHeartbeats 4000000\n\n" ++ String.join (fs.map (renderDecl .lean))

theorem Op.symbol_correct (t : Target) (op : Op) (x y : UInt64) :
    BinSem t x y (op.symbol t) op.test (op.calc x y) := by
  cases t <;> cases op <;> constructor

theorem render_correct (t : Target) (k : Nat) (ρ : Nat → UInt64) (e : Expr)
    (h : e.well k = true) : TextEval t k ρ (render t e) e.condition (e.eval ρ) := by
  induction e with
  | lit n =>
    simp only [Expr.well, decide_eq_true_eq] at h
    cases t <;> exact .lit n h
  | arg i =>
    simp only [Expr.well, decide_eq_true_eq] at h
    exact .arg i h
  | bin op a b iha ihb =>
    simp only [Expr.well, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨ca, cb⟩, ha⟩, hb⟩ := h
    have x := iha ha
    have y := ihb hb
    rw [ca] at x
    rw [cb] at y
    exact .bin x y (op.symbol_correct t _ _)
  | ite g a b ihg iha ihb =>
    simp only [Expr.well, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨cg, ca⟩, cb⟩, hg⟩, ha⟩, hb⟩ := h
    have cond := ihg hg
    have x := iha ha
    have y := ihb hb
    rw [cg] at cond
    rw [ca] at x
    rw [cb] at y
    have same : (if g.eval ρ ≠ 0 then a.eval ρ else b.eval ρ) =
        (if g.eval ρ = 1 then a.eval ρ else b.eval ρ) := by
      rcases cond.condition_is_bit with bit | bit <;> simp [bit]
    rw [Expr.eval_branch _ _ _ _ cg, same]
    cases t <;> exact .branch cond x y

private theorem join_cons (s : String) (xs : List String) :
    String.join (s :: xs) = s ++ String.join xs := by
  have aux (ys : List String) (a b : String) :
      List.foldl (· ++ ·) (a ++ b) ys = a ++ List.foldl (· ++ ·) b ys := by
    induction ys generalizing b with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons, List.foldl_cons, String.append_assoc, ih]
  simp only [String.join, List.foldl_cons, String.empty_append]
  simpa using aux xs s ""

theorem binders_correct (t : Target) (k : Nat) : Signature t 0 k (binders t k) := by
  unfold binders
  rw [List.range_eq_range']
  generalize (0 : Nat) = i
  induction k generalizing i with
  | zero => exact .nil i
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, join_cons]
    have ok := Signature.cons (ih (i+1))
    cases t <;> by_cases h : i = 0 <;> simpa [binder, h] using ok

theorem decls_correct (t : Target) (fs : List Fn) (h : unitOK fs = true) :
    Decls t fs (String.join (fs.map (renderDecl t))) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    simp only [unitOK, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨cond, hw⟩, rest⟩ := h
    have ok : ∀ ρ, TextEval t f.params.length ρ (render t f.body) false (f.body.eval ρ) := by
      intro ρ
      rw [← cond]
      exact render_correct _ _ _ _ hw
    have after := ih rest
    rw [List.map_cons, join_cons]
    cases t <;> exact .cons (binders_correct _ _) ok after

theorem emitC_correct (fs : List Fn) (h : unitOK fs = true) : UnitSem .c fs (emitC fs) :=
  .intro (decls_correct .c fs h)

theorem emitLean_correct (fs : List Fn) (h : unitOK fs = true) : UnitSem .lean fs (emitLean fs) :=
  .intro (decls_correct .lean fs h)

end CLean
