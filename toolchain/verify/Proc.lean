import LoopSource

/-!
An unsigned statement language over one borrowed state struct. Each pointer
field denotes a separate live span of uint64_t cells. Its size is a ghost
argument. Failed reads or writes have no successful execution derivation.
-/
namespace CLean.Proc

structure State where
  word : String → UInt64
  size : String → Nat
  cell : String → Nat → UInt64

def State.set (s : State) (x : String) (v : UInt64) : State :=
  {s with word := fun y => if y = x then v else s.word y}

def State.write (s : State) (x : String) (i : Nat) (v : UInt64) : State :=
  {s with cell := fun y j => if y = x ∧ j = i then v else s.cell y j}

inductive Expr where
  | lit (n : Nat)
  | field (x : String)
  | get (x : String) (index : Expr)
  | bin (op : Op) (a b : Expr)
  deriving Repr, DecidableEq

structure Guard where
  op : Op
  a : Expr
  b : Expr
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | seq (first rest : Stmt)
  | assign (x : String) (e : Expr)
  | store (x : String) (index e : Expr)
  | branch (g : Guard) (yes no : Stmt)
  | loop (g : Guard) (body : Stmt)
  | call (name : String)
  deriving Repr, DecidableEq

structure Function where
  name : String
  body : Stmt
  deriving Repr, DecidableEq

structure Program where
  fields : List String
  spans : List String
  functions : List Function
  deriving Repr, DecidableEq

def Program.lookup (p : Program) (name : String) : Option Stmt :=
  (p.functions.find? (·.name == name)).map Function.body

def Expr.eval (s : State) : Expr → Option UInt64
  | .lit n => some (UInt64.ofNat n)
  | .field x => some (s.word x)
  | .get x index => do
    let i ← index.eval s
    if i.toNat < s.size x then some (s.cell x i.toNat) else none
  | .bin op a b => do
    let x ← a.eval s
    let y ← b.eval s
    match op with
    | .add => some (x + y)
    | .sub => some (x - y)
    | .mul => some (x * y)
    | .band => some (x &&& y)
    | .bor => some (x ||| y)
    | .bxor => some (x ^^^ y)
    | _ => none

def Guard.eval (g : Guard) (s : State) : Option Bool := do
  let x ← g.a.eval s
  let y ← g.b.eval s
  match g.op with
  | .eq => some (x == y)
  | .ne => some (x != y)
  | .lt => some (decide (x < y))
  | .le => some (decide (x ≤ y))
  | .gt => some (decide (x > y))
  | .ge => some (decide (x ≥ y))
  | _ => none

/-- Finite, fault-free execution. Guards and operands are pure. A call
    uses the callee's actual body on the same borrowed struct. -/
inductive Runs (p : Program) : Stmt → State → State → Prop where
  | skip : Runs p .skip s s
  | seq : Runs p a s t → Runs p b t u → Runs p (.seq a b) s u
  | assign : e.eval s = some v → Runs p (.assign x e) s (s.set x v)
  | store : index.eval s = some i → i.toNat < s.size x → e.eval s = some v →
      Runs p (.store x index e) s (s.write x i.toNat v)
  | yes : g.eval s = some true → Runs p a s t → Runs p (.branch g a b) s t
  | no : g.eval s = some false → Runs p b s t → Runs p (.branch g a b) s t
  | stop : g.eval s = some false → Runs p (.loop g body) s s
  | step : g.eval s = some true → Runs p body s t → Runs p (.loop g body) t u →
      Runs p (.loop g body) s u
  | call : p.lookup name = some body → Runs p body s t → Runs p (.call name) s t

variable {p : Program} {c d : Stmt} {s t u : State}

theorem Runs.deterministic (h : Runs p c s t) (other : Runs p c s u) : t = u := by
  induction h generalizing u with
  | skip => cases other; rfl
  | assign ha => cases other; congr 1; grind
  | store hi _ hv => cases other; congr 1 <;> grind
  | seq _ _ first second =>
    cases other with
    | seq h k => cases first h; exact second k
  | yes hg _ ih => cases other with
    | yes _ h => exact ih h
    | no => grind
  | no hg _ ih => cases other with
    | yes => grind
    | no _ h => exact ih h
  | stop hg => cases other <;> grind
  | step hg _ _ first rest =>
    cases other with
    | stop => grind
    | step _ h k => cases first h; exact rest k
  | call hp _ ih =>
    cases other with
    | call h k => rw [hp] at h; cases h; exact ih k

/-- A postcondition relates the original state to the complete final state,
    so frame conditions and caller-owned invariants can cross calls. -/
def Total (p : Program) (c : Stmt) (pre : State → Prop) (post : State → State → Prop) :=
  ∀ s, pre s → ∃ t, Runs p c s t ∧ post s t

variable {P : State → Prop} {Q : State → State → Prop}

theorem Total.unique (h : Total p c P Q) (hs : P s) :
    ∃ t, Runs p c s t ∧ Q s t ∧ ∀ u, Runs p c s u → u = t := by
  obtain ⟨t, ht, hq⟩ := h s hs
  exact ⟨t, ht, hq, fun _ other => other.deterministic ht⟩

theorem Total.call {name : String} (h : Total p c P Q) (link : p.lookup name = some c) :
    Total p (.call name) P Q := by
  intro s hs
  obtain ⟨t,ht,hq⟩ := h s hs
  exact ⟨t,.call link ht,hq⟩

theorem Total.thenDo {R : State → State → Prop} (h : Total p c P Q)
    (k : ∀ s, P s → Total p d (Q s) (fun _ t => R s t)) : Total p (.seq c d) P R := by
  intro s hs
  obtain ⟨t,ht,hq⟩ := h s hs
  obtain ⟨u,hu,hr⟩ := k s hs t hq
  exact ⟨u,.seq ht hu,hr⟩

/-- Supply a preserved invariant and any natural-valued ranking function.
    Checking the guard itself is part of the proof, including indexed loads. -/
theorem Total.whileLoop {g : Guard} {body : Stmt} (I : State → Prop) (rank : State → Nat)
    (test : ∀ s, I s → ∃ b, g.eval s = some b)
    (advance : Total p body (fun s => I s ∧ g.eval s = some true)
      (fun s t => I t ∧ rank t < rank s)) :
    Total p (.loop g body) I (fun _ t => I t ∧ g.eval t = some false) := by
  intro s hs
  induction s using (measure rank).wf.induction with
  | h s ih =>
    obtain ⟨b,hb⟩ := test s hs
    cases b with
    | false => exact ⟨s,.stop hb,hs,hb⟩
    | true =>
      obtain ⟨t,hst,ht,lt⟩ := advance s ⟨hs,hb⟩
      obtain ⟨u,htu,hu⟩ := ih t lt ht
      exact ⟨u,.step hb hst htu,hu⟩

end CLean.Proc
