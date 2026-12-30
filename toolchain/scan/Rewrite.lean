import Schedule
namespace CLean.Scan

def Equivalent (x y : Expr) := ∀ p i, eval p i x = eval p i y

/- A table proof works for ANY one-byte function, including operations
   synthesized after this library is frozen. Loads in the two contexts
   are holes for a common (possibly stateful) subexpression. -/
def context : Expr → Bool
  | .load _ | .lit _ => true
  | .bin _ a b => context a && context b
  | .pick c a b => context c && context a && context b
  | .delay .. => false

def plug (s : Expr) : Expr → Expr
  | .load _ => s
  | .lit k => .lit k
  | .bin op a b => .bin op (plug s a) (plug s b)
  | .pick c a b => .pick (plug s c) (plug s a) (plug s b)
  | .delay d a => .delay d (plug s a)

def atByte (x : Expr) (v : UInt8) := eval (fun _ => v) 0 x

theorem substitution (x s : Expr) (ok : context x) (p : Bytes) (i : Nat) :
    eval p i (plug s x) = atByte x (eval p i s) := by
  unfold atByte
  induction x with
  | load | lit => rfl
  | bin op a b ha hb =>
    simp [context] at ok
    simp only [plug, eval, ha ok.1, hb ok.2]
  | pick c a b hc ha hb =>
    simp [context] at ok
    simp only [plug, eval, hc ok.1.1, ha ok.1.2, hb ok.2]
  | delay => contradiction

def table (a b : Expr) : Bool :=
  (List.range 256).all fun n => atByte a n.toUInt8 == atByte b n.toUInt8

theorem pointwise (s a b : Expr) (ca : context a) (cb : context b) (ok : table a b) :
    Equivalent (plug s a) (plug s b) := by
  intro p i
  rw [substitution a s ca, substitution b s cb]
  let v := eval p i s
  have h := List.all_eq_true.mp ok v.toNat (List.mem_range.mpr v.toNat_lt)
  simpa using h

def zero : Expr := .lit 0
def active (x : Expr) := Expr.bin .ne x zero

/-- Merge two filters before evaluating the selected data. Predicates
    need not be 0/1 masks. -/
theorem pushdown (c d x : Expr) :
    Equivalent (.pick c (.pick d x zero) zero)
      (.pick (.bin .band (active c) (active d)) x zero) := by
  intro p i
  by_cases a : eval p i c = 0 <;> by_cases b : eval p i d = 0 <;>
    simp [eval, active, zero, Op.eval, a, b] <;> rfl

/-- Factor a common predicate, with the exact side condition needed
    to avoid introducing work on rejected lanes. -/
theorem factor (op : Op) (c a b : Expr) (z : op.eval 0 0 = 0) :
    Equivalent (.bin op (.pick c a zero) (.pick c b zero))
      (.pick c (.bin op a b) zero) := by
  intro p i
  by_cases h : eval p i c = 0 <;> simp [eval,zero,h,z]

inductive Edit where
  | unary (subject a b : Expr)
  | push (c d a : Expr)
  | merge (op : Op) (c a b : Expr)
  deriving Repr

def Edit.valid : Edit → Bool
  | .unary _ a b => context a && context b && table a b
  | .push .. => true
  | .merge op .. => op.eval 0 0 == 0

def Edit.pair : Edit → Expr × Expr
  | .unary s a b => (plug s a, plug s b)
  | .push c d a => (.pick c (.pick d a zero) zero,
                    .pick (.bin .band (active c) (active d)) a zero)
  | .merge op c a b => (.bin op (.pick c a zero) (.pick c b zero), .pick c (.bin op a b) zero)

theorem justified (e : Edit) (ok : e.valid) : Equivalent e.pair.1 e.pair.2 := by
  cases e with
  | unary s a b =>
    simp [Edit.valid] at ok
    exact pointwise _ _ _ ok.1.1 ok.1.2 ok.2
  | push => apply pushdown
  | merge op c a b => exact factor op c a b (by simpa [Edit.valid] using ok)

def replace (a b : Expr) (x : Expr) : Expr :=
  if a = x then b else match x with
    | .bin op l r => .bin op (replace a b l) (replace a b r)
    | .pick c l r => .pick (replace a b c) (replace a b l) (replace a b r)
    | .delay d t => .delay d (replace a b t)
    | .load k => .load k
    | .lit v => .lit v

theorem congruent (a b : Expr) (ok : Equivalent a b) (t : Expr) :
    Equivalent t (replace a b t) := by
  intro p i
  induction t generalizing i with
  | lit | load =>
    rw [replace]; split
    · subst a; apply ok
    · rfl
  | bin op l r hl hr =>
    rw [replace]; split
    · subst a; apply ok
    · simp only [eval, ← hl, ← hr]
  | pick c l r hc hl hr =>
    rw [replace]; split
    · subst a; apply ok
    · simp only [eval, ← hc, ← hl, ← hr]
  | delay d t ih =>
    rw [replace]; split
    · subst a; apply ok
    · simp only [eval, ← ih]

def transform (edits : List Edit) (o : Output) : Output :=
  edits.foldl (fun r e => {r with term := replace e.pair.1 e.pair.2 r.term}) o

theorem preserve (edits : List Edit) (ok : edits.all Edit.valid) (o : Output) (p : Bytes) (n : Nat) :
    (transform edits o).value p n = o.value p n := by
  induction edits generalizing o with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    change (transform es _).value p n = _
    rw [ih ok.2]
    have eq := congruent _ _ (justified e ok.1) o.term p
    simp only [Output.value, ← eq]

/-- A diagnostic read by the synthesizer only on failed proof attempts.
    The proof itself uses the exhaustive check above. -/
def counterexample (edits : List Edit) : Option (Nat × Nat) := Id.run do
  for (e,i) in edits.zipIdx do
    if let .unary _ a b := e then
      for n in [:256] do
        if atByte a n.toUInt8 != atByte b n.toUInt8 then return some (i,n)
  return none

end CLean.Scan
