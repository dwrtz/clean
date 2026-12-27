import Syntax

namespace CLean

/-!
The declarative grammar consumes *all* of its token string. A derivation's
level is the binding strength of its outermost operator, with 8 for atoms and
0 for conditionals. Equal precedence on the left but strictly higher precedence
on the right gives left associativity. Parentheses reset the level to 8
without changing whether the expression denotes a test or a word.
-/
inductive Derives (names : List String) : Nat → List Tok → Expr → Prop where
  | lit {n : Nat} (fits : n < 2^64) :
      Derives names 8 [.lit n] (.lit n)
  | arg {s : String} {i : Nat} (found : names[i]? = some s) :
      Derives names 8 [.id s] (.arg i)
  | group {p ts e} (inner : Derives names p ts e) :
      Derives names 8 (.lp :: (ts ++ [.rp])) e
  | bin {p q xs ys x y} {op : Op}
      (lhs : Derives names p xs x) (rhs : Derives names q ys y)
      (left : op.level ≤ p) (right : op.level < q)
      (hx : x.condition = false) (hy : y.condition = false) :
      Derives names op.level (xs ++ .op op :: ys) (.bin op x y)
  | ite {p q r gs xs ys g x y}
      (guard : Derives names p gs g) (yes : Derives names q xs x) (no : Derives names r ys y)
      (hg : g.condition = true) (hx : x.condition = false) (hy : y.condition = false) :
      Derives names 0 (gs ++ .q :: (xs ++ .colon :: ys)) (.ite g x y)

/-- The root of a checked function must produce a word. -/
def Parsed (names : List String) (ts : List Tok) (e : Expr) : Prop :=
  e.condition = false ∧ ∃ level, Derives names level ts e

-- During parsing the unused suffix is explicit. The prefix and the
-- derivation witnessing it live in Prop and are erased at runtime.
private structure Part (ns : List String) (input : List Tok) where
  e : Expr
  rest : List Tok
  level : Nat
  witness : ∃ xs, input = xs ++ rest ∧ Derives ns level xs e

namespace Part

variable {ns : List String} {ts more tail : List Tok}

private def grouped (v : Part ns ts) (close : v.rest = .rp :: more) : Part ns (.lp :: ts) :=
  ⟨v.e, more, 8, by
    obtain ⟨xs, hv, d⟩ := v.witness
    exact ⟨_, by simp [hv, close], .group d⟩⟩

private def binary {op : Op} (l : Part ns ts) (next : l.rest = .op op :: more)
    (r : Part ns more) (hl : op.level ≤ l.level) (hr : op.level < r.level)
    (hx : l.e.condition = false) (hy : r.e.condition = false) : Part ns ts :=
  ⟨.bin op l.e r.e, r.rest, op.level, by
    obtain ⟨xs, lv, ld⟩ := l.witness
    obtain ⟨ys, rv, rd⟩ := r.witness
    exact ⟨_, by simp [lv, next, rv], .bin ld rd hl hr hx hy⟩⟩

private def conditional (g : Part ns ts) (q : g.rest = .q :: more)
    (x : Part ns more) (colon : x.rest = .colon :: tail) (y : Part ns tail)
    (hg : g.e.condition = true) (hx : x.e.condition = false) (hy : y.e.condition = false) :
    Part ns ts :=
  ⟨.ite g.e x.e y.e, y.rest, 0, by
    obtain ⟨gs, gv, gd⟩ := g.witness
    obtain ⟨xs, xv, xd⟩ := x.witness
    obtain ⟨ys, yv, yd⟩ := y.witness
    exact ⟨_, by simp [gv, q, xv, colon, yv], .ite gd xd yd hg hx hy⟩⟩
end Part

/-- None as accumulator means an atom is due. Some means a left operand is
available and the next operator may extend it. Every recursive call consumes
fuel. Exhaustion rejects and cannot bypass the grammar. -/
private def climb (ns : List String) :
    Nat → Nat → (ts : List Tok) → Option (Part ns ts) → Option (Part ns ts)
  | 0, _, _, _ => none
  | fuel+1, floor, ts, none => do
    match ts with
    | .lit n :: rest =>
      if h : n < 2^64 then
        climb ns fuel floor _ (some ⟨.lit n, rest, 8, ⟨[.lit n], rfl, .lit h⟩⟩)
      else none
    | .id s :: rest =>
      let i := ns.idxOf s
      if h : ns[i]? = some s then
        climb ns fuel floor _ (some ⟨.arg i, rest, 8, ⟨[.id s], rfl, .arg h⟩⟩)
      else none
    | .lp :: more =>
      let v ← climb ns fuel 0 more none
      match close : v.rest with
      | .rp :: _ => climb ns fuel floor _ (some (v.grouped close))
      | _ => none
    | _ => none
  | fuel+1, floor, ts, some l => do
    match next : l.rest with
    | .op op :: more =>
      if op.level < floor then return l
      let r ← climb ns fuel (op.level+1) more none
      if h : op.level ≤ l.level ∧ op.level < r.level ∧
          l.e.condition = false ∧ r.e.condition = false then
        climb ns fuel floor ts (some (l.binary next r h.1 h.2.1 h.2.2.1 h.2.2.2))
      else none
    | .q :: more =>
      if floor ≠ 0 then return l
      let x ← climb ns fuel 0 more none
      match colon : x.rest with
      | .colon :: tail =>
        let y ← climb ns fuel 0 tail none
        if h : l.e.condition = true ∧ x.e.condition = false ∧ y.e.condition = false then
          some (l.conditional next x colon y h.1 h.2.1 h.2.2)
        else none
      | _ => none
    | _ => some l

def parseExpr (names : List String) (ts : List Tok) : Option Expr :=
  match climb names (2*ts.length + 2) 0 ts none with
  | none => none
  | some v => if v.rest = [] ∧ v.e.condition = false then some v.e else none

theorem parseExpr_sound {names ts e} (h : parseExpr names ts = some e) :
    Parsed names ts e := by
  unfold parseExpr at h
  split at h
  · contradiction
  next v _ =>
    split at h
    · next hv =>
        obtain ⟨xs, eq, d⟩ := v.witness
        have same : ts = xs := by simpa [hv.1] using eq
        have result := Option.some.inj h
        subst xs
        rw [← result]
        exact ⟨hv.2, _, d⟩
    · contradiction

end CLean
