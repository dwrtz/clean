import Std

namespace CL

-- Clients supply states whose scalar inputs and initialized buffer elements
-- are unsigned 64-bit values. Sizes count words. Each buffer argument denotes
-- independent caller-owned storage, with no invalidation during a call.
def maxWord : Nat := 18446744073709551615

structure Buf where
  size : Nat
  data : Nat → Nat

def Buf.put (b : Buf) (i x : Nat) : Buf :=
  { b with data := fun j => if j = i then x else b.data j }

@[simp] theorem Buf.put_size (b : Buf) (i x : Nat) :
    (b.put i x).size = b.size := rfl

@[simp] theorem Buf.put_same (b : Buf) (i x : Nat) :
    (b.put i x).data i = x := by simp [Buf.put]

@[simp] theorem Buf.put_other (b : Buf) (i x j : Nat) (h : j ≠ i) :
    (b.put i x).data j = b.data j := by simp [Buf.put, h]

theorem Buf.put_preserves (b : Buf) (i x : Nat)
    (hb : ∀ j, j < b.size → b.data j ≤ maxWord) (hx : x ≤ maxWord) :
    ∀ j, j < (b.put i x).size → (b.put i x).data j ≤ maxWord := by
  intro j hj
  by_cases h : j = i
  · simpa [h] using hx
  · rw [Buf.put_other _ _ _ _ h]
    exact hb j hj

-- Expressions are side-effect free. A failed check propagates through all
-- evaluated operands. A skipped branch or short-circuited operand is unevaluated.
abbrev Expr (S α : Type) := S → Option α

-- Outer none is a failed check or exhausted fuel. Inner none is fallthrough,
-- and inner some is an early or final return. Only loops consume fuel.
abbrev Cmd (S R : Type) := Nat → S → Option (S × Option R)

variable {S R α : Type}

def lit (x : α) : Expr S α := fun _ => some x
def get (f : S → α) : Expr S α := fun s => some (f s)

def load (f : S → Buf) (i : Expr S Nat) : Expr S Nat := fun s => do
  let j ← i s
  if j < (f s).size then some ((f s).data j) else none

-- Reject unsigned wrap even when a C implementation would define it.
def add (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if x + y ≤ maxWord then some (x + y) else none

def sub (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y ≤ x then some (x - y) else none

def mul (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if x * y ≤ maxWord then some (x * y) else none

def udiv (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y = 0 then none else some (x / y)

def umod (a b : Expr S Nat) : Expr S Nat := fun s => do
  let x ← a s
  let y ← b s
  if y = 0 then none else some (x % y)

def lt (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) < (← b s))

def le (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≤ (← b s))

def gt (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) > (← b s))

def ge (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≥ (← b s))

def eq (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) = (← b s))

def ne (a b : Expr S Nat) : Expr S Bool := fun s => do
  return decide ((← a s) ≠ (← b s))

def both (a b : Expr S Bool) : Expr S Bool := fun s => do
  if ← a s then b s else some false

def either (a b : Expr S Bool) : Expr S Bool := fun s => do
  if ← a s then some true else b s

def neg (a : Expr S Bool) : Expr S Bool := fun s => do
  return !(← a s)

def skip : Cmd S R := fun _ s => some (s, none)

def assign (f : S → Nat → S) (x : Expr S Nat) : Cmd S R := fun _ s => do
  let v ← x s
  some (f s v, none)

def store (f : S → Buf) (update : S → Buf → S) (i v : Expr S Nat) : Cmd S R :=
  fun _ s => do
    let j ← i s
    let x ← v s
    if j < (f s).size then some (update s ((f s).put j x), none) else none

def ret (x : Expr S R) : Cmd S R := fun _ s => do
  let v ← x s
  some (s, some v)

def seq (a b : Cmd S R) : Cmd S R := fun fuel s => do
  let (t, r) ← a fuel s
  match r with
  | none => b fuel t
  | some v => some (t, some v)

def branch (c : Expr S Bool) (yes no : Cmd S R) : Cmd S R := fun fuel s => do
  if ← c s then yes fuel s else no fuel s

-- Fuel bounds nesting and repeated guard evaluations. Sequential commands
-- receive the same budget, so a proof can pick any common sufficient bound.
def loop (c : Expr S Bool) (body : Cmd S R) : Cmd S R
  | 0, _ => none
  | f+1, s => do
    if ← c s then
      let (t, r) ← body f s
      match r with
      | none => loop c body f t
      | some v => some (t, some v)
    else some (s, none)

def Total (program : Cmd S R) (s : S) (post : S → R → Prop) : Prop :=
  ∃ fuel t r, program fuel s = some (t, some r) ∧ post t r

theorem seq_continue {a b : Cmd S R} {fuel : Nat} {s t : S}
    (h : a fuel s = some (t, none)) : seq a b fuel s = b fuel t := by
  simp [seq, h]

theorem seq_return {a b : Cmd S R} {fuel : Nat} {s t : S} {r : R}
    (h : a fuel s = some (t, some r)) : seq a b fuel s = some (t, some r) := by
  simp [seq, h]

theorem seq_fail {a b : Cmd S R} {fuel : Nat} {s : S}
    (h : a fuel s = none) : seq a b fuel s = none := by
  simp [seq, h]

theorem total_seq {a b : Cmd S R} {s t : S} {post : S → R → Prop}
    (h : ∀ fuel, a fuel s = some (t, none)) (k : Total b t post) :
    Total (seq a b) s post := by
  obtain ⟨fuel, u, v, run, ok⟩ := k
  exact ⟨fuel, u, v, (seq_continue (h fuel)).trans run, ok⟩

theorem total_ret {x : Expr S R} {s : S} {v : R} {post : S → R → Prop}
    (h : x s = some v) (ok : post s v) : Total (ret x) s post := by
  exact ⟨0, s, v, by simp [ret, h], ok⟩

-- An invariant ensures defined guard evaluation and a safe body step.
-- A strictly decreasing natural measure bounds the number of true guards.
-- The extra unit of fuel permits the final false guard evaluation.
theorem loop_ok (c : Expr S Bool) (body : Cmd S R) (inv : S → Prop) (measure : S → Nat)
    (guard : ∀ s, inv s → ∃ b, c s = some b)
    (step : ∀ s, inv s → c s = some true → ∀ f, measure s ≤ f →
      ∃ t, body f s = some (t, none) ∧ inv t ∧ measure t < measure s)
    (s : S) (initial : inv s) (fuel : Nat) (enough : measure s < fuel) :
    ∃ t, loop c body fuel s = some (t, none) ∧ inv t ∧ c t = some false := by
  induction fuel generalizing s with
  | zero => omega
  | succ f ih =>
    obtain ⟨b, test⟩ := guard s initial
    cases b with
    | false => exact ⟨s, by simp [loop, test], initial, test⟩
    | true =>
      obtain ⟨t, bodyRun, preserved, decreased⟩ := step s initial test f (by omega)
      obtain ⟨u, nextRun, finalInv, done⟩ := ih t preserved (by omega)
      exact ⟨u, by simp [loop, test, bodyRun, nextRun], finalInv, done⟩

theorem total_loop (c : Expr S Bool) (body rest : Cmd S R) (inv : S → Prop)
    (measure : S → Nat) (post : S → R → Prop)
    (guard : ∀ s, inv s → ∃ b, c s = some b)
    (step : ∀ s, inv s → c s = some true → ∀ f, measure s ≤ f →
      ∃ t, body f s = some (t, none) ∧ inv t ∧ measure t < measure s)
    (finish : ∀ t, inv t → c t = some false → ∀ f,
      ∃ u r, rest f t = some (u, some r) ∧ post u r)
    (s : S) (initial : inv s) : Total (seq (loop c body) rest) s post := by
  let fuel := measure s + 1
  obtain ⟨t, run, ok, done⟩ := loop_ok c body inv measure guard step s initial fuel (Nat.lt_succ_self _)
  obtain ⟨u, r, finalRun, hp⟩ := finish t ok done fuel
  exact ⟨fuel, u, r, (seq_continue run).trans finalRun, hp⟩

end CL


namespace CL

def Buf.ok (b : Buf) : Prop :=
  b.size ≤ maxWord / 8 ∧ ∀ i, i < b.size → b.data i ≤ maxWord

theorem Buf.ok_put {b : Buf} (h : b.ok) (i : Nat) {x : Nat} (hx : x ≤ maxWord) :
    (b.put i x).ok := ⟨h.1, Buf.put_preserves b i x h.2 hx⟩

def Meets {S R : Type} (post : S → R → Prop) : Option (S × Option R) → Prop
  | some (s, some r) => post s r
  | _ => False

theorem total0 {S R : Type} {c : Cmd S R} {s : S} {post : S → R → Prop}
    (h : Meets post (c 0 s)) : Total c s post := by
  generalize e : c 0 s = result at h
  rcases result with _ | ⟨t, _ | r⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨0, t, r, e, h⟩

end CL
open CL
namespace Project

namespace F_fill
structure Args where
  p_dst : CL.Buf
  p_n : Nat
  p_x : Nat
def valid (a : Args) : Prop := a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_x ≤ maxWord
end F_fill

namespace F_fill

def pre (a : Args) : Prop := a.p_n ≤ a.p_dst.size

def filled (a t : Args) (k : Nat) : Prop :=
  t.p_n = a.p_n ∧ t.p_x = a.p_x ∧ t.p_dst.size = a.p_dst.size ∧
  (∀ j, j < k → t.p_dst.data j = a.p_x) ∧
  (∀ j, k ≤ j → j < a.p_dst.size → t.p_dst.data j = a.p_dst.data j)

def post (a t : Args) (r : Nat) : Prop :=
  r = a.p_n ∧ filled a t a.p_n

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, 1, 42⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_fill

namespace F_fill
structure State where
  a : Args
  v_i : Nat
def init (a : Args) : State := ⟨a, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_x)))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_i)))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_fill

namespace F_fill

def inv (a : Args) (s : State) : Prop :=
  s.v_i ≤ a.p_n ∧ filled a s.a s.v_i

theorem proved : Claim := by
  intro a legal room
  have count : a.p_n ≤ maxWord := legal.2.1
  unfold pre at room
  unfold body
  apply CL.total_seq (t := init a)
  · intro fuel
    rfl
  apply CL.total_loop _ _ _ (inv a) (fun s => a.p_n - s.v_i)
  · intro s _
    simp [cond1, CL.lt, CL.get]
  · intro s state active fuel _
    obtain ⟨_, sameN, sameX, sameSize, before, after⟩ := state
    simp [cond1, CL.lt, CL.get, sameN] at active
    have inside : s.v_i < s.a.p_dst.size := by omega
    have fits : s.v_i + 1 ≤ maxWord := by omega
    let t : State := ⟨{s.a with p_dst := s.a.p_dst.put s.v_i s.a.p_x}, s.v_i + 1⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · simp [step1, CL.seq, CL.store, CL.assign, CL.get, CL.add, CL.lit, inside, fits, t]
    · refine ⟨active, sameN, sameX, sameSize, ?_, ?_⟩
      · intro j hj
        change j < s.v_i + 1 at hj
        change (s.a.p_dst.put s.v_i s.a.p_x).data j = a.p_x
        by_cases atCursor : j = s.v_i
        · simp [atCursor, sameX]
        · rw [CL.Buf.put_other _ _ _ _ atCursor]
          exact before j (by omega)
      · intro j hj inBounds
        change s.v_i + 1 ≤ j at hj
        change (s.a.p_dst.put s.v_i s.a.p_x).data j = a.p_dst.data j
        rw [CL.Buf.put_other _ _ _ _ (by omega)]
        exact after j (by omega) inBounds
    · change a.p_n - (s.v_i + 1) < a.p_n - s.v_i
      omega
  · intro s state done fuel
    obtain ⟨bound, facts⟩ := state
    simp [cond1, CL.lt, CL.get, facts.1] at done
    have eqn : s.v_i = a.p_n := by omega
    rw [eqn] at facts
    exact ⟨s, s.v_i, rfl, eqn, facts⟩
  · simp [inv, init, filled]

end F_fill

theorem checked_fill : F_fill.Claim := F_fill.proved
theorem possible_fill : ∃ a : F_fill.Args, F_fill.valid a ∧ F_fill.pre a := F_fill.witness
#print axioms checked_fill
#print axioms possible_fill
end Project
