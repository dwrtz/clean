import Proc
import Region

/-!
Connect one active UInt64 region interval to a named procedure pointer.
The procedure sees relative indices. Other pointer fields are independent.
Only successful procedures supply an execution derivation.
-/
namespace CLean.Borrow

open Proc Region

variable {b b' d : Block UInt64} {a t : Handle} {x y : String}
variable {s u : State} {i : Nat} {v : UInt64} {p : Proc.Program} {c : Proc.Stmt}

/-- Map an active interval to one field, preserving all other state.
The fallback cell value is inaccessible to checked procedure expressions. -/
def view (_ : owns b a) (x : String) (s : State) : State :=
  { s with
    size := fun y => if y = x then a.hi - a.lo else s.size y
    cell := fun y j => if y = x then (Region.read b a j).getD 0 else s.cell y j }

def borrow (b : Block UInt64) (a : Handle) (x : String) (s : State) : Option State :=
  if h : owns b a then some (view h x s) else none

theorem accepted : (borrow b a x s).isSome = true ↔ owns b a := by
  unfold borrow
  split <;> simp_all

theorem other_field (h : owns b a) (diff : y ≠ x) (s : State) :
    (view h x s).size y = s.size y ∧ (view h x s).cell y = s.cell y := by
  simp [view, diff]

/-- Only values in the live interval constrain the machine state. -/
structure Models (b : Block UInt64) (a : Handle) (x : String) (s : State) : Prop where
  owner : owns b a
  size : s.size x = a.hi - a.lo
  cell : ∀ j, j < s.size x → Region.read b a j = some (s.cell x j)

theorem projected (h : owns b a) (x : String) (s : State) : Models b a x (view h x s) := by
  refine ⟨h, by simp [view], ?_⟩
  intro j bound
  simp [view] at bound
  have accessOK : access b a j := ⟨h, by omega⟩
  simp [view, Region.read, accessOK]

theorem borrowed (ok : borrow b a x s = some u) : Models b a x u := by
  unfold borrow at ok
  split at ok
  · next h => cases ok; exact projected h x s
  · contradiction

theorem Models.bound (m : Models b a x s) : i < s.size x ↔ access b a i := by
  rw [m.size]
  exact ⟨fun h => ⟨m.owner, by omega⟩, fun h => by have := h.2; omega⟩

/-- Index expression failures and out-of-bounds reads agree exactly. -/
theorem Models.get (m : Models b a x s) (idx : Proc.Expr) :
    (Proc.Expr.get x idx).eval s = (idx.eval s).bind (fun j => Region.read b a j.toNat) := by
  rw [Proc.Expr.eval]
  cases eq : idx.eval s with
  | none => rfl
  | some j =>
    change (if j.toNat < s.size x then some (s.cell x j.toNat) else none) = Region.read b a j.toNat
    split
    · next h => exact (m.cell _ h).symm
    · next h =>
        exact ((reject_access (mt m.bound.mpr h) 0).1).symm

/-- Evaluate a procedure store's operands, then perform the same checked
    write on the region. The index is the actual UInt64 expression value. -/
def store (b : Block UInt64) (a : Handle) (s : State) (idx val : Proc.Expr) :
    Option (Block UInt64) := do
  let j ← idx.eval s
  let v ← val.eval s
  write b a j.toNat v

theorem stored {idx val : Proc.Expr} :
    store b a s idx val = some b' ↔
    ∃ j v, idx.eval s = some j ∧ val.eval s = some v ∧ write b a j.toNat v = some b' := by
  simp [store, Option.bind_eq_some_iff]

theorem Models.store_iff (m : Models b a x s) (p : Proc.Program) (idx val : Proc.Expr) :
    (∃ u, Runs p (.store x idx val) s u) ↔ (store b a s idx val).isSome = true := by
  constructor
  · rintro ⟨u,h⟩
    cases h with
    | store hi bound hv =>
      simp only [store, hi, hv]
      exact write_iff.mpr (m.bound.mp bound)
  · intro ok
    obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨j,w,hi,hv,hw⟩ := stored.mp hb
    have a := write_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hw⟩)
    exact ⟨_,.store hi (m.bound.mpr a) hv⟩

private theorem keep_owner (ok : write b a i v = some b') (h : owns b t) : owns b' t := by
  have prior : access b t 0 := ⟨h, by simpa using h.2.1⟩
  exact ((write_access ok t 0).mpr prior).1

theorem Models.after_write (m : Models b a x s) (ok : write b a i v = some b') :
    Models b' a x (s.write x i v) := by
  refine ⟨keep_owner ok m.owner, m.size, ?_⟩
  intro j bound
  by_cases same : j = i
  · subst j
    simpa [State.write] using read_after_write ok
  · have diff : a.lo+i ≠ a.lo+j := by omega
    rw [frame ok diff]
    simpa [State.write, same] using m.cell j bound

/-- The corresponding final procedure state exists and agrees with the new
    block, including the modified cell and every other cell of this span. -/
theorem Models.store_run (m : Models b a x s) {idx val : Proc.Expr}
    (ok : store b a s idx val = some b') (p : Proc.Program) :
    ∃ u, Runs p (.store x idx val) s u ∧ Models b' a x u := by
  obtain ⟨j,w,hi,hv,hw⟩ := stored.mp ok
  have a := write_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hw⟩)
  exact ⟨_,.store hi (m.bound.mpr a) hv, m.after_write hw⟩

/-- A procedure may update the borrowed interval. Every other active
    interval retains ownership and the same observable values. -/
structure Effect (a : Handle) (b b' : Block UInt64) : Prop where
  history : History b b'
  frame : ∀ t, owns b t → a ≠ t → owns b' t ∧ ∀ j, Region.read b' t j = Region.read b t j

theorem Effect.refl (a : Handle) (b : Block UInt64) : Effect a b b :=
  ⟨.idle _, fun _ h _ => ⟨h, fun _ => rfl⟩⟩

theorem Effect.trans (first : Effect a b b') (second : Effect a b' d) : Effect a b d := by
  refine ⟨.trans first.history second.history, ?_⟩
  intro t owned diff
  obtain ⟨live, kept⟩ := first.frame t owned diff
  obtain ⟨after, same⟩ := second.frame t live diff
  exact ⟨after, fun j => (same j).trans (kept j)⟩

theorem Effect.put (ok : write b a i v = some b') : Effect a b b' :=
  ⟨.put ok, fun _ h diff => ⟨keep_owner ok h, other_owner ok h diff⟩⟩

theorem store_frame {idx val : Proc.Expr} (ok : store b a s idx val = some b') :
    Effect a b b' := by
  obtain ⟨_,_,_,_,hw⟩ := stored.mp ok
  exact .put hw

private theorem Models.step (m : Models b a x s) {y : String} (bound : i < s.size y) (v : UInt64) :
    ∃ b', Models b' a x (s.write y i v) ∧ Effect a b b' := by
  by_cases same : x = y
  · subst y
    have ok := write_iff (v := v) |>.mpr (m.bound.mp bound)
    obtain ⟨b', hw⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨b', m.after_write hw, .put hw⟩
  · refine ⟨b, ⟨m.owner, m.size, ?_⟩, .refl _ _⟩
    intro j valid
    simpa [State.write, same] using m.cell j valid

/-- Lift a complete finite execution, including calls and loops. Stores to
    unrelated pointer fields are independent of this allocation. -/
theorem Models.run (m : Models b a x s) (ok : Runs p c s u) :
    ∃ b', Models b' a x u ∧ Effect a b b' := by
  induction ok generalizing b with
  | skip => exact ⟨b,m,.refl _ _⟩
  | assign _ => exact ⟨b,⟨m.owner, m.size, m.cell⟩,.refl _ _⟩
  | store _ bound _ => exact m.step bound _
  | seq _ _ first second | step _ _ _ first second =>
    obtain ⟨mid,model,one⟩ := first m
    obtain ⟨last,result,two⟩ := second model
    exact ⟨last,result,one.trans two⟩
  | yes _ _ ih | no _ _ ih | call _ _ ih => exact ih m
  | stop _ => exact ⟨b,m,.refl _ _⟩

/-- Reuse an existing total-correctness contract on a borrowed interval. -/
theorem Models.total {pre : State → Prop} {post : State → State → Prop}
    (m : Models b a x s) (spec : Total p c pre post) (ready : pre s) :
    ∃ u b', Runs p c s u ∧ post s u ∧ Models b' a x u ∧ Effect a b b' := by
  obtain ⟨u,run,postcondition⟩ := spec s ready
  obtain ⟨b',matched,effect⟩ := m.run run
  exact ⟨u,b',run,postcondition,matched,effect⟩

/-- The exact region update for any particular successful procedure store. -/
theorem Models.matches_store (m : Models b a x s) {idx val : Proc.Expr}
    (run : Runs p (.store x idx val) s u) :
    ∃ b', store b a s idx val = some b' ∧ Models b' a x u ∧ Effect a b b' := by
  have success := (m.store_iff p idx val).mp ⟨u,run⟩
  obtain ⟨b',ok⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨_,other,model⟩ := m.store_run ok p
  exact ⟨b',ok,other.deterministic run ▸ model,store_frame ok⟩

end CLean.Borrow
