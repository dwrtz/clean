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

structure Obj where
  f_data : CL.Buf
  f_cap : Nat
  f_left : Nat
  f_right : Nat

namespace F_push_left
structure Args where
  p_s : Obj
  p_x : Nat
def valid (a : Args) : Prop := a.p_s.f_data.ok ∧ a.p_s.f_cap ≤ maxWord ∧ a.p_s.f_left ≤ maxWord ∧ a.p_s.f_right ≤ maxWord ∧ a.p_x ≤ maxWord
end F_push_left

namespace F_push_right
structure Args where
  p_s : Obj
  p_x : Nat
def valid (a : Args) : Prop := a.p_s.f_data.ok ∧ a.p_s.f_cap ≤ maxWord ∧ a.p_s.f_left ≤ maxWord ∧ a.p_s.f_right ≤ maxWord ∧ a.p_x ≤ maxWord
end F_push_right

namespace F_pop_left
structure Args where
  p_s : Obj
  p_out : CL.Buf
def valid (a : Args) : Prop := a.p_s.f_data.ok ∧ a.p_s.f_cap ≤ maxWord ∧ a.p_s.f_left ≤ maxWord ∧ a.p_s.f_right ≤ maxWord ∧ a.p_out.ok
end F_pop_left

namespace F_pop_right
structure Args where
  p_s : Obj
  p_out : CL.Buf
def valid (a : Args) : Prop := a.p_s.f_data.ok ∧ a.p_s.f_cap ≤ maxWord ∧ a.p_s.f_left ≤ maxWord ∧ a.p_s.f_right ≤ maxWord ∧ a.p_out.ok
end F_pop_right

-- The left stack grows upward from zero and the right stack grows downward
-- from cap. A larger backing buffer is allowed. Its tail must remain intact.
def Well (s : Obj) : Prop :=
  s.f_cap ≤ s.f_data.size ∧ s.f_left + s.f_right ≤ s.f_cap

def Separated (s : Obj) : Prop :=
  (∀ i, i < s.f_left → i < s.f_data.size) ∧
  (∀ j, j < s.f_right → s.f_cap - j - 1 < s.f_data.size) ∧
  (∀ i j, i < s.f_left → j < s.f_right → i < s.f_cap - j - 1)

def Full (s : Obj) : Prop := s.f_left + s.f_right = s.f_cap
instance (s : Obj) : Decidable (Full s) := by unfold Full; infer_instance

-- An interior state with both stacks nonempty and one free slot.
def sample : Obj := ⟨⟨3, fun i => if i = 0 then 10 else 20⟩, 3, 1, 1⟩

namespace F_push_left

def pre (a : Args) : Prop := Well a.p_s

def pushed (a : Args) : Args :=
  {a with p_s := {a.p_s with
    f_data := a.p_s.f_data.put a.p_s.f_left a.p_x
    f_left := a.p_s.f_left + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if Full a.p_s then r = false ∧ t = a
  else r = true ∧ t = pushed a ∧ t.p_s.f_data.data a.p_s.f_left = a.p_x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 30⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_push_left

namespace F_push_right

def pre (a : Args) : Prop := Well a.p_s

def pushed (a : Args) : Args :=
  {a with p_s := {a.p_s with
    f_data := a.p_s.f_data.put (a.p_s.f_cap - a.p_s.f_right - 1) a.p_x
    f_right := a.p_s.f_right + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if Full a.p_s then r = false ∧ t = a
  else r = true ∧ t = pushed a ∧ t.p_s.f_data.data (t.p_s.f_cap - t.p_s.f_right) = a.p_x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 30⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_push_right

namespace F_pop_left

def pre (a : Args) : Prop := Well a.p_s ∧ 0 < a.p_out.size

def top (a : Args) : Nat := a.p_s.f_data.data (a.p_s.f_left - 1)

def popped (a : Args) : Args :=
  ⟨{a.p_s with f_left := a.p_s.f_left - 1}, a.p_out.put 0 (top a)⟩

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if a.p_s.f_left = 0 then r = false ∧ t = a
  else r = true ∧ t = popped a ∧ t.p_out.data 0 = top a

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_pop_left

namespace F_pop_right

def pre (a : Args) : Prop := Well a.p_s ∧ 0 < a.p_out.size

def top (a : Args) : Nat := a.p_s.f_data.data (a.p_s.f_cap - a.p_s.f_right)

def popped (a : Args) : Args :=
  ⟨{a.p_s with f_right := a.p_s.f_right - 1}, a.p_out.put 0 (top a)⟩

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ Separated t.p_s ∧
  if a.p_s.f_right = 0 then r = false ∧ t = a
  else r = true ∧ t = popped a ∧ t.p_out.data 0 = top a

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [sample, valid, pre, Well, CL.Buf.ok, maxWord]
  intro i _
  split <;> decide

end F_pop_right

namespace F_push_left
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.add (CL.get (fun s : State => s.a.p_s.f_left)) (CL.get (fun s : State => s.a.p_s.f_right))) (CL.get (fun s : State => s.a.p_s.f_cap))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_s.f_data) (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_data := x}}}) (CL.get (fun s : State => s.a.p_s.f_left)) (CL.get (fun s : State => s.a.p_x)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_left := x}}}) (CL.add (CL.get (fun s : State => s.a.p_s.f_left)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_push_left

namespace F_push_right
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.add (CL.get (fun s : State => s.a.p_s.f_left)) (CL.get (fun s : State => s.a.p_s.f_right))) (CL.get (fun s : State => s.a.p_s.f_cap))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_s.f_data) (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_data := x}}}) (CL.sub (CL.sub (CL.get (fun s : State => s.a.p_s.f_cap)) (CL.get (fun s : State => s.a.p_s.f_right))) (CL.lit (1 : Nat))) (CL.get (fun s : State => s.a.p_x)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_right := x}}}) (CL.add (CL.get (fun s : State => s.a.p_s.f_right)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_push_right

namespace F_pop_left
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_s.f_left)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (CL.load (fun s : State => s.a.p_s.f_data) (CL.sub (CL.get (fun s : State => s.a.p_s.f_left)) (CL.lit (1 : Nat)))))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_left := x}}}) (CL.sub (CL.get (fun s : State => s.a.p_s.f_left)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_pop_left

namespace F_pop_right
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.eq (CL.get (fun s : State => s.a.p_s.f_right)) (CL.lit (0 : Nat))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (CL.load (fun s : State => s.a.p_s.f_data) (CL.sub (CL.get (fun s : State => s.a.p_s.f_cap)) (CL.get (fun s : State => s.a.p_s.f_right)))))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_s := {s.a.p_s with f_right := x}}}) (CL.sub (CL.get (fun s : State => s.a.p_s.f_right)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_pop_right

theorem separated_of_well {s : Obj} (h : Well s) : Separated s := by
  unfold Well at h
  unfold Separated
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

namespace F_push_left

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, x⟩ := legal
  have ⟨physical, space⟩ := shape
  have sum : a.p_s.f_left + a.p_s.f_right ≤ maxWord := by omega
  by_cases full : Full a.p_s
  · refine ⟨0, init a, false, ?_, ?_⟩
    · unfold Full at full
      simp [body, init, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret, cap, full]
    · exact ⟨⟨data, cap, left, right, x⟩, shape, separated_of_well shape, by simp [full, init]⟩
  have gap : a.p_s.f_left + a.p_s.f_right ≠ a.p_s.f_cap := full
  have next : a.p_s.f_left + 1 ≤ maxWord := by omega
  have slot : a.p_s.f_left < a.p_s.f_data.size := by omega
  have kept : pre (pushed a) := by
    simp only [pre, Well, pushed, CL.Buf.put_size]
    omega
  refine ⟨0, init (pushed a), true, ?_, ?_⟩
  · simp [body, init, pushed, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret,
          CL.skip, CL.store, CL.assign, sum, gap, slot, next]
  · refine ⟨⟨CL.Buf.ok_put data _ x, cap, next, right, x⟩, kept, separated_of_well kept, ?_⟩
    simp [init, full, pushed]

end F_push_left

namespace F_push_right

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, x⟩ := legal
  have ⟨physical, space⟩ := shape
  have sum : a.p_s.f_left + a.p_s.f_right ≤ maxWord := by omega
  by_cases full : Full a.p_s
  · refine ⟨0, init a, false, ?_, ?_⟩
    · unfold Full at full
      simp [body, init, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret, cap, full]
    · exact ⟨⟨data, cap, left, right, x⟩, shape, separated_of_well shape, by simp [full, init]⟩
  have gap : a.p_s.f_left + a.p_s.f_right ≠ a.p_s.f_cap := full
  have next : a.p_s.f_right + 1 ≤ maxWord := by omega
  have sub1 : a.p_s.f_right ≤ a.p_s.f_cap := by omega
  have sub2 : 1 ≤ a.p_s.f_cap - a.p_s.f_right := by omega
  have slot : (a.p_s.f_cap - a.p_s.f_right - 1) < a.p_s.f_data.size := by omega
  have kept : pre (pushed a) := by
    simp only [pre, Well, pushed, CL.Buf.put_size]
    omega
  refine ⟨0, init (pushed a), true, ?_, ?_⟩
  · simp [body, init, pushed, CL.seq, CL.branch, CL.eq, CL.add, CL.get, CL.lit, CL.ret,
          CL.skip, CL.store, CL.assign, sum, gap, slot, next, CL.sub, sub1, sub2]
  · refine ⟨⟨CL.Buf.ok_put data _ x, cap, left, next, x⟩, kept, separated_of_well kept, ?_⟩
    simp [init, full, pushed, Nat.sub_sub]

end F_push_right

namespace F_pop_left

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, out⟩ := legal
  have ⟨⟨physical, space⟩, writable⟩ := shape
  by_cases empty : a.p_s.f_left = 0
  · refine ⟨0, init a, false, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · exact ⟨⟨data, cap, left, right, out⟩, shape, separated_of_well shape.1, by simp [empty, init]⟩
  have positive : 1 ≤ a.p_s.f_left := by omega
  have next : a.p_s.f_left - 1 ≤ maxWord := by omega
  have slot : a.p_s.f_left - 1 < a.p_s.f_data.size := by omega
  have value : top a ≤ maxWord := data.2 _ slot
  have kept : pre (popped a) := by
    simp only [pre, Well, popped, CL.Buf.put_size]
    omega
  refine ⟨0, init (popped a), true, ?_, ?_⟩
  · simp [body, init, popped, top, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.load, CL.store, CL.assign, CL.sub, empty, slot, positive, writable]
  · refine ⟨⟨data, cap, next, right, CL.Buf.ok_put out 0 value⟩, kept, separated_of_well kept.1, ?_⟩
    simp [init, empty, popped]

end F_pop_left

namespace F_pop_right

theorem proved : Claim := by
  intro a legal shape
  obtain ⟨data, cap, left, right, out⟩ := legal
  have ⟨⟨physical, space⟩, writable⟩ := shape
  by_cases empty : a.p_s.f_right = 0
  · refine ⟨0, init a, false, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, empty]
    · exact ⟨⟨data, cap, left, right, out⟩, shape, separated_of_well shape.1, by simp [empty, init]⟩
  have positive : 1 ≤ a.p_s.f_right := by omega
  have next : a.p_s.f_right - 1 ≤ maxWord := by omega
  have sub : a.p_s.f_right ≤ a.p_s.f_cap := by omega
  have slot : a.p_s.f_cap - a.p_s.f_right < a.p_s.f_data.size := by omega
  have value : top a ≤ maxWord := data.2 _ slot
  have kept : pre (popped a) := by
    simp only [pre, Well, popped, CL.Buf.put_size]
    omega
  refine ⟨0, init (popped a), true, ?_, ?_⟩
  · simp [body, init, popped, top, CL.seq, CL.branch, CL.eq, CL.get, CL.lit, CL.ret, CL.skip,
          CL.load, CL.store, CL.assign, CL.sub, empty, slot, positive, writable, sub]
  · refine ⟨⟨data, cap, left, next, CL.Buf.ok_put out 0 value⟩, kept, separated_of_well kept.1, ?_⟩
    simp [init, empty, popped]

end F_pop_right

theorem checked_push_left : F_push_left.Claim := F_push_left.proved
theorem possible_push_left : ∃ a : F_push_left.Args, F_push_left.valid a ∧ F_push_left.pre a := F_push_left.witness
#print axioms checked_push_left
#print axioms possible_push_left
theorem checked_push_right : F_push_right.Claim := F_push_right.proved
theorem possible_push_right : ∃ a : F_push_right.Args, F_push_right.valid a ∧ F_push_right.pre a := F_push_right.witness
#print axioms checked_push_right
#print axioms possible_push_right
theorem checked_pop_left : F_pop_left.Claim := F_pop_left.proved
theorem possible_pop_left : ∃ a : F_pop_left.Args, F_pop_left.valid a ∧ F_pop_left.pre a := F_pop_left.witness
#print axioms checked_pop_left
#print axioms possible_pop_left
theorem checked_pop_right : F_pop_right.Claim := F_pop_right.proved
theorem possible_pop_right : ∃ a : F_pop_right.Args, F_pop_right.valid a ∧ F_pop_right.pre a := F_pop_right.witness
#print axioms checked_pop_right
#print axioms possible_pop_right
end Project
