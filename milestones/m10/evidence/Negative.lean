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
namespace Case_count_equal
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.ge (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (_ : State) (y : Nat) => y = hits specimen.p_src.data specimen.p_ceiling 3)
      (body f (init specimen)) := by
    rw [run]
    exact ok.1
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          change 2 = 1 at bad
          contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_count_equal

namespace Case_lost_increment
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (0 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (_ : State) (y : Nat) => y = hits specimen.p_src.data specimen.p_ceiling 3)
      (body f (init specimen)) := by
    rw [run]
    exact ok.1
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          change 0 = 1 at bad
          contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_lost_increment

namespace Case_wrong_return
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_i))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (_ : State) (y : Nat) => y = hits specimen.p_src.data specimen.p_ceiling 3)
      (body f (init specimen)) := by
    rw [run]
    exact ok.1
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          change 3 = 1 at bad
          contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_wrong_return

namespace Case_missing_clip
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (u : State) (_ : Nat) => u.a.p_dst.data 1 = min (specimen.p_src.data 1) specimen.p_ceiling)
      (body f (init specimen)) := by
    rw [run]
    exact ok.2.2.2 1 (by decide)
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          change 7 = 4 at bad
          contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_missing_clip

namespace Case_missed_last
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (u : State) (_ : Nat) => u.a.p_dst.data 2 = min (specimen.p_src.data 2) specimen.p_ceiling)
      (body f (init specimen)) := by
    rw [run]
    exact ok.2.2.2 2 (by decide)
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        change 9 = 2 at bad
        contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_missed_last

namespace Case_neighbor_store
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (_ : State) (_ : Nat) => True)
      (body f (init specimen)) := by
    rw [run]
    exact trivial
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          exact bad

#print axioms refuted
end Project.F_clip_chunk
end Case_neighbor_store

namespace Case_neighbor_read
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide


theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have bad : CL.Meets (fun (_ : State) (_ : Nat) => True)
      (body f (init specimen)) := by
    rw [run]
    exact trivial
  cases f with
  | zero => exact bad
  | succ f =>
    cases f with
    | zero => exact bad
    | succ f =>
      cases f with
      | zero => exact bad
      | succ f =>
        cases f with
        | zero => exact bad
        | succ f =>
          exact bad

#print axioms refuted
end Project.F_clip_chunk
end Case_neighbor_read

namespace Case_no_progress
namespace Project

namespace F_clip_chunk
structure Args where
  p_src : CL.Buf
  p_dst : CL.Buf
  p_n : Nat
  p_ceiling : Nat
def valid (a : Args) : Prop := a.p_src.ok ∧ a.p_dst.ok ∧ a.p_n ≤ maxWord ∧ a.p_ceiling ≤ maxWord
end F_clip_chunk

namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk

namespace F_clip_chunk
structure State where
  a : Args
  v_i : Nat
  v_count : Nat
def init (a : Args) : State := ⟨a, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n)))
def step1 : CL.Cmd State Nat := (CL.seq (CL.branch (CL.gt (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_ceiling))) (CL.seq (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_ceiling)))
    (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.add (CL.get (fun s : State => s.v_count)) (CL.lit (1 : Nat))))) (CL.store (fun s : State => s.a.p_dst) (fun (s : State) x => {s with a := {s.a with p_dst := x}}) (CL.get (fun s : State => s.v_i)) (CL.load (fun s : State => s.a.p_src) (CL.get (fun s : State => s.v_i)))))
    (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (0 : Nat)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_count := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_count))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_clip_chunk


end Project

namespace Project.F_clip_chunk
def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide

-- The interpreter has a finite fuel cap. This proof covers every natural budget.
theorem stuck (f : Nat) (s : State) (i : s.v_i = 0) (n : s.a.p_n = 3)
    (src : s.a.p_src = specimen.p_src) (dst : s.a.p_dst.size = 3)
    (c : s.a.p_ceiling = 4) : CL.loop cond1 step1 f s = none := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    let t : State := {s with a := {s.a with p_dst := s.a.p_dst.put 0 4}}
    have test : cond1 s = some true := by simp [cond1,CL.lt,CL.get,i,n]
    have step : step1 f s = some (t,none) := by
      simp [step1,CL.seq,CL.branch,CL.store,CL.gt,CL.assign,CL.load,CL.get,CL.lit,CL.add,
        src,specimen,dst,c,i,t]
    rw [CL.loop,test]
    simpa [step] using ih t i n src dst c

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
  have fail : body f (init specimen) = none := by
    unfold body
    rw [CL.seq_continue (t := init specimen), CL.seq_continue (t := init specimen)]
    · exact CL.seq_fail (stuck f (init specimen) rfl rfl rfl rfl rfl)
    · rfl
    · rfl
  rw [fail] at run
  contradiction

#print axioms refuted
end Project.F_clip_chunk
end Case_no_progress


namespace FJ

-- The empty input is handled before division. A request of zero asks for
-- caller-only execution. There are never more lanes than input elements.
def width (n asked : Nat) : Nat := min n (max 1 asked)

theorem width_le (n asked : Nat) : width n asked ≤ n :=
  Nat.min_le_left _ _

theorem width_pos {n : Nat} (asked : Nat) (hn : 0 < n) : 0 < width n asked := by
  unfold width
  omega

-- The first n % w chunks receive one extra element each.
def cut (n w i : Nat) : Nat := i * (n / w) + min i (n % w)

@[simp] theorem cut_zero (n w : Nat) : cut n w 0 = 0 := by
  simp [cut]

theorem cut_end (n w : Nat) (hw : 0 < w) : cut n w w = n := by
  have rem := Nat.mod_lt n hw
  unfold cut
  rw [Nat.min_eq_right (Nat.le_of_lt rem)]
  exact Nat.div_add_mod n w

variable {n w s i j x : Nat}

theorem cut_step (n w i : Nat) :
    cut n w (i+1) = cut n w i + n / w + (if i < n % w then 1 else 0) := by
  unfold cut
  rw [Nat.succ_mul]
  split <;> omega

theorem cut_mono (n w : Nat) (ij : i ≤ j) : cut n w i ≤ cut n w j := by
  have := Nat.mul_le_mul_right (n / w) ij
  unfold cut
  omega

theorem cut_strict (wn : w ≤ n) (ij : i < j) (jw : j ≤ w) :
    cut n w i < cut n w j := by
  have := Nat.mul_lt_mul_of_pos_right ij (Nat.div_pos wn (by omega))
  unfold cut
  omega

theorem cut_le (hw : 0 < w) (iw : i ≤ w) : cut n w i ≤ n := by
  exact Nat.le_trans (cut_mono n w iw) (Nat.le_of_eq (cut_end n w hw))

-- No overflow in either the product or the subsequent sum of the C formula.
theorem cut_arithmetic (hw : 0 < w) (iw : i ≤ w) :
    i * (n / w) ≤ cut n w i ∧ cut n w i ≤ n :=
  ⟨Nat.le_add_right _ _, cut_le hw iw⟩

-- Only s threads actually started. The caller runs lane s and takes the
-- entire unassigned suffix, even when the first attempted spawn failed.
def start (n w j : Nat) : Nat := cut n w j
def stop (n w s j : Nat) : Nat := if j < s then cut n w (j+1) else n

@[simp] theorem stop_caller (n w s : Nat) : stop n w s s = n := by
  simp [stop]

theorem bounds (wn : w ≤ n) (sw : s < w) (js : j ≤ s) :
    start n w j < stop n w s j ∧ stop n w s j ≤ n := by
  have hw : 0 < w := by omega
  unfold start stop
  split
  · exact ⟨cut_strict wn (by omega) (by omega), cut_le hw (by omega)⟩
  · have h := cut_strict wn (by omega : j < w) (Nat.le_refl w)
    rw [cut_end n w hw] at h
    exact ⟨h, Nat.le_refl n⟩

theorem separated (wn : w ≤ n) (sw : s < w) (ij : i < j) (js : j ≤ s) :
    stop n w s i ≤ start n w j := by
  rw [stop, if_pos (by omega), start]
  by_cases adjacent : i+1 = j
  · simp only [adjacent, Nat.le_refl]
  · exact Nat.le_of_lt (cut_strict wn (by omega) (by omega))

def owns (n w s j x : Nat) : Prop :=
  j ≤ s ∧ start n w j ≤ x ∧ x < stop n w s j

theorem owner_unique (wn : w ≤ n) (sw : s < w)
    (left : owns n w s i x) (right : owns n w s j x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans (separated wn sw lt right.1) right.2.1) left.2.2)
  · exact eq
  · exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans (separated wn sw gt left.1) left.2.1) right.2.2)

private theorem owner_exists (w s : Nat) (xn : x < n) : ∃ j, owns n w s j x := by
  induction s with
  | zero => exact ⟨0,Nat.le_refl _, by simp [start], by simpa using xn⟩
  | succ s ih =>
    by_cases tail : start n w (s+1) ≤ x
    · exact ⟨s+1,Nat.le_refl _,tail, by simpa using xn⟩
    obtain ⟨j,le,lo,hi⟩ := ih
    refine ⟨j,by omega,lo,?_⟩
    rw [stop,if_pos (by omega)]
    by_cases eq : j = s
    · subst j
      exact Nat.lt_of_not_ge tail
    · rwa [stop,if_pos (by omega)] at hi

theorem coverage (wn : w ≤ n) (sw : s < w) (xn : x < n) :
    ∃ j, owns n w s j x ∧ ∀ i, owns n w s i x → i = j := by
  obtain ⟨j,owner⟩ := owner_exists w s xn
  exact ⟨j,owner,fun _ h => owner_unique wn sw h owner⟩

-- The caller's contribution is ready first. The parent adds one result
-- after each successful join, in increasing order of thread index.
def fold (v : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => v s
  | j+1 => fold v s j + v j

variable {P v : Nat → Nat}

theorem fold_prefix (base : P 0 = 0) (mono : ∀ i j, i ≤ j → P i ≤ P j)
    (each : ∀ j, j ≤ s → v j = P (stop n w s j) - P (start n w j))
    (js : j ≤ s) :
    fold v s j = P n - P (cut n w s) + P (cut n w j) := by
  induction j with
  | zero => simp [fold, each s (Nat.le_refl _), start, base]
  | succ j ih =>
    have before := mono _ _ (cut_mono n w (Nat.le_succ j))
    rw [fold, ih (by omega), each j (by omega), stop, if_pos (by omega), start]
    rw [Nat.add_assoc, Nat.add_sub_of_le before]

theorem reduction (wn : w ≤ n) (sw : s < w) (base : P 0 = 0)
    (mono : ∀ i j, i ≤ j → P i ≤ P j) (bound : ∀ i, P i ≤ i)
    (each : ∀ j, j ≤ s → v j = P (stop n w s j) - P (start n w j)) :
    fold v s s = P n ∧ ∀ j, j ≤ s → fold v s j ≤ n := by
  have last : P (cut n w s) ≤ P n :=
    mono _ _ (Nat.le_trans (Nat.le_of_lt (bounds wn sw (Nat.le_refl s)).1)
      (bounds wn sw (Nat.le_refl s)).2)
  constructor
  · rw [fold_prefix base mono each (Nat.le_refl s)]
    exact Nat.sub_add_cancel last
  · intro j js
    have previous := mono _ _ (cut_mono n w js)
    have := bound n
    rw [fold_prefix base mono each js]
    omega

end FJ


namespace FJ

-- 48 is sizeof(Job) on the target ABI, checked by the launcher.
def hasJobs (n asked : Nat) (alloc : Bool) : Bool :=
  let w := width n asked
  decide (1 < w ∧ w - 1 ≤ 18446744073709551615 / 48) && alloc

-- Stop at the first denied creation. A bit after a failure cannot revive a launch.
def launches (permit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 =>
    let s := launches permit m
    if s = m ∧ permit m = true then m+1 else s

def plan (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) : Nat :=
  if hasJobs n asked alloc then launches permit (width n asked - 1) else 0

theorem safe_bytes {n asked : Nat} {alloc : Bool} (yes : hasJobs n asked alloc = true) :
    1 < width n asked ∧ 0 < (width n asked - 1) * 48 ∧
    (width n asked - 1) * 48 ≤ 18446744073709551615 ∧ alloc = true := by
  simp [hasJobs] at yes
  exact ⟨yes.1.1,by omega,by omega,yes.2⟩

theorem launches_spec (permit : Nat → Bool) (m : Nat) :
    launches permit m ≤ m ∧ (∀ j, j < launches permit m → permit j = true) ∧
    (launches permit m < m → permit (launches permit m) = false) := by
  induction m with
  | zero => simp [launches]
  | succ m ih =>
    obtain ⟨bound,earlier,failed⟩ := ih
    simp only [launches]
    split
    next yes =>
      refine ⟨Nat.le_refl _,?_,by omega⟩
      intro j hj
      by_cases eq : j = m
      · exact eq.symm ▸ yes.2
      exact earlier j (by omega)
    next no =>
      refine ⟨by omega,earlier,?_⟩
      intro _
      by_cases eq : launches permit m = m
      · rw [eq]
        exact Bool.eq_false_iff.mpr (fun ok => no ⟨eq,ok⟩)
      exact failed (by omega)

theorem plan_spec (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) :
    let s := plan n asked alloc permit
    let jobs := hasJobs n asked alloc
    s ≤ width n asked - 1 ∧ (jobs = false → s = 0) ∧
    (∀ j, j < s → permit j = true) ∧
    (jobs = true → s < width n asked - 1 → permit s = false) := by
  cases h : hasJobs n asked alloc with
  | false => simp [plan,h]
  | true => simpa [plan,h] using launches_spec permit (width n asked - 1)

theorem plan_lt {n : Nat} (asked : Nat) (alloc : Bool) (permit : Nat → Bool)
    (hn : 0 < n) : plan n asked alloc permit < width n asked := by
  have := (plan_spec n asked alloc permit).1
  have := width_pos asked hn
  omega

theorem plan_success {n asked : Nat} {alloc : Bool} {permit : Nat → Bool}
    (jobs : hasJobs n asked alloc = true)
    (all : ∀ j, j < width n asked - 1 → permit j = true) :
    plan n asked alloc permit = width n asked - 1 := by
  obtain ⟨le,_,_,failed⟩ := plan_spec n asked alloc permit
  apply Nat.le_antisymm le
  apply Nat.le_of_not_lt
  exact fun h => Bool.noConfusion ((failed jobs h).symm.trans (all _ h))

theorem plan_denied {n asked j : Nat} {alloc : Bool} {permit : Nat → Bool}
    (jobs : hasJobs n asked alloc = true) (valid : j < width n asked - 1)
    (earlier : ∀ i, i < j → permit i = true) (no : permit j = false) :
    plan n asked alloc permit = j := by
  obtain ⟨_,_,ok,failed⟩ := plan_spec n asked alloc permit
  rcases Nat.lt_trichotomy (plan n asked alloc permit) j with h|h|h
  · exact False.elim (Bool.noConfusion ((earlier _ h).symm.trans (failed jobs (by omega))))
  · exact h
  · exact False.elim (Bool.noConfusion ((ok j h).symm.trans no))

-- A done event represents the end of all memory accesses by that lane.
-- Lane s is the caller's suffix, a no-op for n = 0. The initial state has
-- metadata iff mem. Closing releases it iff it was acquired.
structure Pool where
  launched : Nat
  joined : Nat
  done : Nat → Bool
  closed : Bool

def Pool.initial : Pool := ⟨0,0,fun _ => false,false⟩

def Pool.finish (h : Pool) (j : Nat) : Pool :=
  {h with done := fun k => if k = j then true else h.done k}

def Pool.allocated (mem : Bool) (h : Pool) : Bool := mem && !h.closed

inductive Step (s : Nat) (mem : Bool) : Pool → Pool → Prop where
  | launch (h : Pool) (live : h.closed = false) (jobs : mem = true) (ready : h.launched < s) :
      Step s mem h {h with launched := h.launched+1}
  | complete (h : Pool) (j : Nat) (live : h.closed = false)
      (owned : j < h.launched ∨ (j = s ∧ h.launched = s)) (pending : h.done j = false) :
      Step s mem h (h.finish j)
  | join (h : Pool) (live : h.closed = false) (caller : h.done s = true)
      (handle : h.joined < h.launched) (finished : h.done h.joined = true) :
      Step s mem h {h with joined := h.joined + 1}
  | close (h : Pool) (live : h.closed = false) (caller : h.done s = true)
      (drained : h.joined = s) : Step s mem h {h with closed := true}

inductive Reach (s : Nat) (mem : Bool) : Pool → Prop where
  | start : Reach s mem Pool.initial
  | next {h t : Pool} : Reach s mem h → Step s mem h t → Reach s mem t

def Safe (s : Nat) (mem : Bool) (h : Pool) : Prop :=
  h.joined ≤ h.launched ∧ h.launched ≤ s ∧ (mem = false → h.launched = 0) ∧
  (∀ j, h.done j = true → j < h.launched ∨ (j = s ∧ h.launched = s)) ∧
  (∀ j, j < h.joined → h.done j = true) ∧
  (h.closed = true → h.joined = s ∧ h.done s = true)

theorem life_safe (s : Nat) (mem : Bool) (h : Pool) (r : Reach s mem h) : Safe s mem h := by
  induction r with
  | start => simp [Safe,Pool.initial]
  | @next h t old step ih =>
    obtain ⟨a,b,c,d,e,g⟩ := ih
    cases step with
    | launch live jobs ready =>
      refine ⟨Nat.le_trans a (Nat.le_succ _),ready,by simp [jobs],?_,e,by simp [live]⟩
      intro j done
      have := d j done
      exact Or.inl (by simp; omega)
    | complete j live owned pending =>
      refine ⟨a,b,c,?_,?_,by simp [Pool.finish,live]⟩
      · intro k done
        by_cases eq : k = j
        · subst k
          exact owned
        exact d k (by simpa [Pool.finish,eq] using done)
      · intro k earlier
        simp [Pool.finish,e k earlier]
    | join live caller handle finished =>
      refine ⟨handle,b,c,d,?_,by simp [live]⟩
      intro k prior
      change k < h.joined + 1 at prior
      by_cases eq : k = h.joined
      · subst k
        exact finished
      exact e k (by omega)
    | close live caller drained =>
      exact ⟨a,b,c,d,e,fun _ => ⟨drained,caller⟩⟩

theorem released {s : Nat} {mem : Bool} {h : Pool} (r : Reach s mem h) (closed : h.closed = true) :
    h.launched = s ∧ h.joined = s ∧ (∀ j, j ≤ s → h.done j = true) ∧
    h.allocated mem = false ∧ ∀ t, ¬ Step s mem h t := by
  obtain ⟨a,b,_,_,e,g⟩ := life_safe _ _ _ r
  obtain ⟨joined,caller⟩ := g closed
  refine ⟨by omega,joined,?_,by simp [Pool.allocated,closed],?_⟩
  · intro j hj
    by_cases eq : j = s
    · subst j
      exact caller
    exact e j (by omega)
  · intro t step
    cases step <;> simp_all

theorem closed {s : Nat} {mem : Bool} {h : Pool} (r : Reach s mem h) (halt : h.closed = true) :
    h.joined = s ∧ h.launched = s ∧ ∀ j, j ≤ s → h.done j = true := by
  obtain ⟨launched,joined,done,_⟩ := released r halt
  exact ⟨joined,launched,done⟩

-- If the caller waits for the next child, its completion is enabled. No
-- ordering constraint is placed on children that finish before this join.
theorem progress (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) (h : Pool)
    (r : Reach (plan n asked alloc permit) (hasJobs n asked alloc) h) (live : h.closed = false) :
    ∃ t, Step (plan n asked alloc permit) (hasJobs n asked alloc) h t := by
  let s := plan n asked alloc permit
  obtain ⟨joined,launched,_,_⟩ := life_safe _ _ _ r
  change h.launched ≤ s at launched
  by_cases more : h.launched < s
  · have allocOK : hasJobs n asked alloc = true := by
      by_cases yes : hasJobs n asked alloc = true
      · exact yes
      have no := Bool.eq_false_iff.mpr yes
      have eq : s = 0 := (plan_spec n asked alloc permit).2.1 no
      omega
    exact ⟨_,.launch h live allocOK more⟩
  have full : h.launched = s := by omega
  cases caller : h.done s with
  | false => exact ⟨_,.complete h s live (Or.inr ⟨rfl,full⟩) caller⟩
  | true =>
    by_cases next : h.joined < h.launched
    · cases done : h.done h.joined with
      | false => exact ⟨_,.complete h h.joined live (Or.inl next) done⟩
      | true => exact ⟨_,.join h live caller next done⟩
    · exact ⟨_,.close h live caller (by change h.joined = s; omega)⟩

-- Completion can occur in any order, including while other threads launch.
-- This witness chooses one serial order to show that closure is reachable.
theorem lifecycle (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) :
    ∃ h, Reach (plan n asked alloc permit) (hasJobs n asked alloc) h ∧ h.closed = true := by
  let s := plan n asked alloc permit
  let mem := hasJobs n asked alloc
  have enabled : mem = false → s = 0 := (plan_spec n asked alloc permit).2.1
  have spawn (k : Nat) (le : k ≤ s) :
      ∃ h, Reach s mem h ∧ h.launched = k ∧ h.joined = 0 ∧ h.closed = false ∧
        (∀ j, j < k → h.done j = true) := by
    induction k with
    | zero => exact ⟨Pool.initial,.start,rfl,rfl,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨h,r,l,j,live,done⟩ := ih (by omega)
      have jobs : mem = true := by cases hm : mem <;> simp_all <;> omega
      let t := {h with launched := h.launched + 1}
      have rt : Reach s mem t := .next r (.launch _ live jobs (by omega))
      have pending : t.done k = false := by
        have allowed := (life_safe _ _ _ r).2.2.2.1
        exact Bool.eq_false_iff.mpr (fun yes => by have := allowed k yes; omega)
      refine ⟨t.finish k,.next rt (.complete _ k live (Or.inl (by simp [t,l])) pending),
              by simp [Pool.finish,t,l],j,live,?_⟩
      intro x hx
      by_cases eq : x = k
      · simp [Pool.finish,eq]
      · simp [Pool.finish,t,eq,done x (by omega)]
  obtain ⟨h,r,l,j,live,done⟩ := spawn s (Nat.le_refl s)
  have caller : ∃ t, Reach s mem t ∧ t.launched = s ∧ t.joined = 0 ∧ t.closed = false ∧
      ∀ x, x ≤ s → t.done x = true := by
    cases state : h.done s with
    | true =>
      refine ⟨h,r,l,j,live,?_⟩
      intro x hx
      by_cases eq : x = s
      · subst x
        exact state
      exact done x (by omega)
    | false =>
      refine ⟨h.finish s,.next r (.complete _ _ live (Or.inr ⟨rfl,l⟩) state),l,j,live,?_⟩
      intro x hx
      by_cases eq : x = s
      · simp [Pool.finish,eq]
      · simp [Pool.finish,eq,done x (by omega)]
  obtain ⟨t,rt,lt,jt,livet,allDone⟩ := caller
  have join (k : Nat) (le : k ≤ s) : Reach s mem {t with joined := k} := by
    induction k with
    | zero => rw [← jt]; exact rt
    | succ k ih =>
      exact .next (ih (by omega)) (.join _ livet (allDone s (by omega))
        (by simp; omega) (allDone k (by omega)))
  exact ⟨_,.next (join s (Nat.le_refl _)) (.close _ livet (allDone s (Nat.le_refl _)) rfl),rfl⟩

end FJ

-- A data-plane schedule allows each active lane to take one loop iteration.
-- It overapproximates overlap by allowing even the last lane to run immediately.
-- Different lanes have disjoint mutable footprints, including at substep granularity.
namespace FJ
open CL

structure Layout where
  n : Nat
  w : Nat
  s : Nat
  width_ok : w ≤ n
  spawned : s < w

def Layout.lo (d : Layout) (j : Nat) := start d.n d.w j
def Layout.hi (d : Layout) (j : Nat) := stop d.n d.w d.s j
def Layout.len (d : Layout) (j : Nat) := d.hi j - d.lo j
def Layout.atIndex (d : Layout) (j i : Nat) := d.lo j + i

theorem Layout.range (d : Layout) {j : Nat} (hj : j ≤ d.s) :
    d.lo j < d.hi j ∧ d.hi j ≤ d.n := bounds d.width_ok d.spawned hj

theorem Layout.inside (d : Layout) {j i : Nat} (hj : j ≤ d.s) (hi : i < d.len j) :
    owns d.n d.w d.s j (d.atIndex j i) ∧ d.atIndex j i < d.n := by
  obtain ⟨lo,up⟩ := d.range hj
  change i < d.hi j - d.lo j at hi
  change (j ≤ d.s ∧ d.lo j ≤ d.lo j + i ∧ d.lo j + i < d.hi j) ∧ d.lo j + i < d.n
  omega

-- A word read or written by one lane cannot be in another lane's destination.
theorem exclusive (d : Layout) {j k i l : Nat} (hj : j ≤ d.s) (hk : k ≤ d.s)
    (hi : i < d.len j) (hl : l < d.len k) (different : j ≠ k) :
    d.atIndex j i ≠ d.atIndex k l := by
  intro eq
  have same := (d.inside hj hi).1
  rw [eq] at same
  exact different (owner_unique d.width_ok d.spawned same (d.inside hk hl).1)

-- The supplied guard and step are the expressions extracted from the worker.
structure Kernel where
  S : Type
  d : Layout
  dst : Buf
  seed : Nat → S
  cursor : S → Nat
  out : S → Buf
  result : S → Nat
  guard : CL.Expr S Bool
  step : CL.Cmd S Nat
  inv : Nat → S → Prop
  value : Nat → Nat
  prefixSum : Nat → Nat

namespace Kernel
variable (k : Kernel)

structure Laws : Prop where
  size : k.dst.size = k.d.n
  initial : ∀ j, j ≤ k.d.s → k.inv j (k.seed j) ∧ k.cursor (k.seed j) = 0
  control : ∀ j u, j ≤ k.d.s → k.inv j u →
    k.cursor u ≤ k.d.len j ∧ k.guard u = some (decide (k.cursor u < k.d.len j))
  advance : ∀ j u, j ≤ k.d.s → k.inv j u → k.cursor u < k.d.len j → ∀ f,
    ∃ v, k.step f u = some (v,none) ∧ k.inv j v ∧ k.cursor v = k.cursor u + 1 ∧
      (k.out v).data (k.cursor u) = k.value (k.d.atIndex j (k.cursor u))
  returned : ∀ j u, j ≤ k.d.s → k.inv j u → k.cursor u = k.d.len j →
    k.result u = k.prefixSum (k.d.hi j) - k.prefixSum (k.d.lo j)
  base : k.prefixSum 0 = 0
  mono : ∀ i j, i ≤ j → k.prefixSum i ≤ k.prefixSum j
  bounded : ∀ i, k.prefixSum i ≤ i

structure World where
  states : Nat → k.S
  memory : Buf

def initial : k.World := ⟨k.seed,k.dst⟩
def write (u : k.World) (j : Nat) (v : k.S) : k.World :=
  let i := k.cursor (u.states j)
  ⟨fun l => if l = j then v else u.states l,
    u.memory.put (k.d.atIndex j i) ((k.out v).data i)⟩

inductive Tick : k.World → k.World → Prop where
  | run (u : k.World) (j f : Nat) (v : k.S) (lane : j ≤ k.d.s)
      (enabled : k.guard (u.states j) = some true)
      (exec : k.step f (u.states j) = some (v,none)) : Tick u (k.write u j v)

inductive Trace : Nat → k.World → Prop where
  | nil : Trace 0 k.initial
  | next {r u v} (before : Trace r u) (one : k.Tick u v) : Trace (r+1) v

def coherent (u : k.World) : Prop :=
  u.memory.size = k.d.n ∧ ∀ j, j ≤ k.d.s →
    k.inv j (u.states j) ∧ ∀ i, i < k.cursor (u.states j) →
      u.memory.data (k.d.atIndex j i) = k.value (k.d.atIndex j i)

def complete (u : k.World) : Prop := ∀ j, j ≤ k.d.s → k.cursor (u.states j) = k.d.len j

def remaining (u : k.World) : Nat :=
  fold (fun j => k.d.len j - k.cursor (u.states j)) k.d.s k.d.s

private theorem fewer {s j : Nat} (hj : j ≤ s) (before after : Nat → Nat)
    (diff : before j = after j + 1) (same : ∀ i, i ≠ j → before i = after i) :
    fold before s s = fold after s s + 1 := by
  have h (r : Nat) (hr : r ≤ s) : fold before s r =
      fold after s r + (if j = s ∨ j < r then 1 else 0) := by
    induction r with
    | zero =>
      by_cases eq : s = j
      · subst j; simpa [fold] using diff
      · simp [fold,same s eq, Ne.symm eq]
    | succ r ih =>
      rw [fold,fold,ih (by omega)]
      by_cases eq : r = j
      · subst r; split <;> split <;> omega
      · rw [same r eq]; split <;> split <;> omega
  simpa [show j = s ∨ j < s by omega] using h s (Nat.le_refl _)

theorem initial_ok (law : k.Laws) : k.coherent k.initial ∧ k.remaining k.initial = k.d.n := by
  constructor
  · refine ⟨law.size,fun j hj => ⟨(law.initial j hj).1,?_⟩⟩
    simp [initial,(law.initial j hj).2]
  · apply (reduction (P := fun i => i) k.d.width_ok k.d.spawned rfl
      (fun _ _ h => h) (fun i => Nat.le_refl i) _).1
    intro j hj
    simp [initial,(law.initial j hj).2,Layout.len,Layout.lo,Layout.hi]

theorem enabled (law : k.Laws) {u : k.World} (ok : k.coherent u)
    {j : Nat} (hj : j ≤ k.d.s) (active : k.cursor (u.states j) < k.d.len j) (f : Nat) :
    k.guard (u.states j) = some true ∧ ∃ v, k.step f (u.states j) = some (v,none) := by
  have inv := (ok.2 j hj).1
  obtain ⟨v,exec,_⟩ := law.advance j _ hj inv active f
  exact ⟨by simp [(law.control j _ hj inv).2,active], v,exec⟩

theorem preservation (law : k.Laws) {u v : k.World} (ok : k.coherent u) (t : k.Tick u v) :
    k.coherent v ∧ k.remaining u = k.remaining v + 1 := by
  cases t with
  | run j f v hj test exec =>
    have inv := (ok.2 j hj).1
    have active : k.cursor (u.states j) < k.d.len j := by
      simpa [(law.control j _ hj inv).2] using test
    obtain ⟨v',run,good,inc,cell⟩ := law.advance j _ hj inv active f
    rw [exec] at run
    cases run
    constructor
    · refine ⟨ok.1,?_⟩
      intro l hl
      by_cases eq : l = j
      · subst l
        simp only [write,if_true]
        refine ⟨good,?_⟩
        intro i hi
        by_cases last : i = k.cursor (u.states j)
        · simp [last,cell]
        rw [Buf.put_other _ _ _ _ (by simp [Layout.atIndex,last])]
        exact (ok.2 j hj).2 i (by omega)
      · simp only [write, if_neg eq]
        refine ⟨(ok.2 l hl).1,?_⟩
        intro i hi
        have le := (law.control l _ hl (ok.2 l hl).1).1
        rw [Buf.put_other _ _ _ _ (exclusive k.d hl hj (Nat.lt_of_lt_of_le hi le) active eq)]
        exact (ok.2 l hl).2 i hi
    · apply fewer hj
      · simp only [write,if_true,inc]
        omega
      · intro i different
        simp [write,different]

theorem invariants (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) :
    k.coherent u ∧ k.remaining u + r = k.d.n := by
  induction tr with
  | nil => exact k.initial_ok law
  | next prev one ih =>
    obtain ⟨good,change⟩ := k.preservation law ih.1 one
    exact ⟨good,by rw [← ih.2,change]; omega⟩

private theorem fold_zero (a : Nat → Nat) (s : Nat) (i : Nat) :
    fold a s i = 0 ↔ a s = 0 ∧ ∀ j, j < i → a j = 0 := by
  induction i with
  | zero => simp [fold]
  | succ i ih =>
    rw [fold,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨⟨hs,pre⟩,last⟩
      refine ⟨hs,?_⟩
      intro j hj
      by_cases eq : j = i
      · rwa [eq]
      · exact pre j (by omega)
    · rintro ⟨hs,pre⟩
      exact ⟨⟨hs,fun j h => pre j (by omega)⟩,pre i (by omega)⟩

theorem done_iff (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) :
    k.complete u ↔ r = k.d.n := by
  obtain ⟨ok,cost⟩ := k.invariants law tr
  have zero : k.remaining u = 0 ↔ r = k.d.n := by omega
  rw [← zero, remaining, fold_zero]
  constructor
  · intro done
    exact ⟨by simp [done _ (Nat.le_refl _)],fun j hj => by simp [done j (Nat.le_of_lt hj)]⟩
  · rintro ⟨last,pre⟩ j hj
    have bound := (law.control j _ hj (ok.2 j hj).1).1
    by_cases eq : j = k.d.s
    · subst j; omega
    have := pre j (by omega)
    omega

-- An unfinished execution can always take another data step. Each such
-- step spends exactly one unit, regardless of which lane was chosen.
theorem progress (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u)
    (left : r < k.d.n) : ∃ v, k.Tick u v := by
  have ok := (k.invariants law tr).1
  have pending : ¬ k.complete u := fun h => Nat.ne_of_lt left ((k.done_iff law tr).mp h)
  unfold complete at pending
  obtain ⟨j,hj⟩ := Classical.not_forall.mp pending
  have inRange : j ≤ k.d.s := Classical.byContradiction (fun h => hj (fun le => False.elim (h le)))
  have bound := (law.control j _ inRange (ok.2 j inRange).1).1
  have ne : k.cursor (u.states j) ≠ k.d.len j := fun he => hj (fun _ => he)
  obtain ⟨guard,v,step⟩ := k.enabled law ok inRange (by omega) 0
  exact ⟨_,.run _ j 0 v inRange guard step⟩

theorem possible (law : k.Laws) : ∃ u, k.Trace k.d.n u := by
  have build (r : Nat) (h : r ≤ k.d.n) : ∃ u, k.Trace r u := by
    induction r with
    | zero => exact ⟨_,.nil⟩
    | succ r ih =>
      obtain ⟨u,tr⟩ := ih (by omega)
      obtain ⟨v,one⟩ := k.progress law tr h
      exact ⟨_,.next tr one⟩
  exact build _ (Nat.le_refl _)

def total (u : k.World) (m : Nat) := fold (fun j => k.result (u.states j)) k.d.s m

theorem correct (law : k.Laws) {r : Nat} {u : k.World} (tr : k.Trace r u) (done : k.complete u) :
    r = k.d.n ∧ u.memory.size = k.d.n ∧
    (∀ x, x < k.d.n → u.memory.data x = k.value x) ∧
    k.total u k.d.s = k.prefixSum k.d.n ∧ (∀ j, j ≤ k.d.s → k.total u j ≤ k.d.n) := by
  have ok := (k.invariants law tr).1
  refine ⟨(k.done_iff law tr).mp done,ok.1,?_,?_⟩
  · intro x hx
    obtain ⟨j,⟨hj,lo,hi⟩,_⟩ := coverage k.d.width_ok k.d.spawned hx
    change k.d.lo j ≤ x at lo
    change x < k.d.hi j at hi
    have lt : x - k.d.lo j < k.cursor (u.states j) := by
      rw [done _ hj,Layout.len]; omega
    simpa [Layout.atIndex,Nat.add_sub_of_le lo] using (ok.2 j hj).2 _ lt
  · exact reduction k.d.width_ok k.d.spawned law.base law.mono law.bounded
      (fun j hj => law.returned j _ hj (ok.2 j hj).1 (done j hj))

end Kernel
end FJ

namespace FJ.Kernel

variable (k : Kernel)

-- The scheduler can expose a lane's result only after the worker has
-- processed every element. A worker can execute during a later launch.
inductive Event (mem : Bool) : Pool → k.World → Nat → Pool → k.World → Nat → Prop where
  | control {h t : Pool} {u : k.World} {r : Nat}
      (op : Step k.d.s mem h t)
      (ready : ∀ j, h.done j = false → t.done j = true → k.cursor (u.states j) = k.d.len j) :
      Event mem h u r t u r
  | work {h : Pool} {u : k.World} {r : Nat} (j f : Nat) (v : k.S)
      (openPool : h.closed = false)
      (launched : j < h.launched ∨ (j = k.d.s ∧ h.launched = k.d.s))
      (active : h.done j = false)
      (guard : k.guard (u.states j) = some true)
      (step : k.step f (u.states j) = some (v,none)) :
      Event mem h u r h (k.write u j v) (r+1)

inductive History (mem : Bool) : Pool → k.World → Nat → Prop where
  | start : History mem Pool.initial k.initial 0
  | next {h t u v r l} (before : History mem h u r) (one : k.Event mem h u r t v l) :
      History mem t v l

variable {mem : Bool} {h t : Pool} {u v : k.World} {r l : Nat}

theorem projects (hist : k.History mem h u r) :
    Reach k.d.s mem h ∧ k.Trace r u ∧
    ∀ j, h.done j = true → j ≤ k.d.s ∧ k.cursor (u.states j) = k.d.len j := by
  induction hist with
  | start => exact ⟨.start,.nil,by simp [Pool.initial]⟩
  | @next h t u v r l before event ih =>
    obtain ⟨pool,data,done⟩ := ih
    cases event with
    | control op ready =>
      have reach : Reach k.d.s mem t := .next pool op
      obtain ⟨_,le,_,ok,_⟩ := life_safe _ _ _ reach
      refine ⟨reach,data,?_⟩
      intro j flag
      cases hj : h.done j with
      | true => exact done j hj
      | false =>
        have := ok j flag
        exact ⟨by omega,ready j hj flag⟩
    | work j f state live launched active guard exec =>
      have bound := (life_safe _ _ _ pool).2.1
      have lane : j ≤ k.d.s := by omega
      refine ⟨pool,.next data (.run u j f state lane guard exec),?_⟩
      intro i flag
      have ne : i ≠ j := by
        intro eq
        subst i
        simp [active] at flag
      simpa [write,ne] using done i flag

theorem history_closed (hist : k.History mem h u r) (halt : h.closed = true) :
    k.complete u ∧ h.joined = k.d.s ∧ h.allocated mem = false := by
  obtain ⟨pool,_,done⟩ := k.projects hist
  obtain ⟨_,joined,allDone,freed,_⟩ := released pool halt
  exact ⟨fun j hj => (done j (allDone j hj)).2,joined,freed⟩

-- After either allocation or creation failure the caller is always
-- available for the remaining suffix. Existing children may finish first.
theorem history_progress (law : k.Laws) (jobs : mem = false → k.d.s = 0)
    (hist : k.History mem h u r) (live : h.closed = false) :
    ∃ t v l, k.Event mem h u r t v l := by
  obtain ⟨pool,data,done⟩ := k.projects hist
  obtain ⟨le,bound,_⟩ := life_safe _ _ _ pool
  by_cases more : h.launched < k.d.s
  · have yes : mem = true := by
      cases eq : mem with
      | false => have := jobs eq; omega
      | true => rfl
    exact ⟨_,_,_,.control (.launch h live yes more) (by intro i no yes; simp [no] at yes)⟩
  have full : h.launched = k.d.s := by omega
  obtain ⟨ok,fuel⟩ := k.invariants law data
  by_cases work : r < k.d.n
  · obtain ⟨_,tick⟩ := k.progress law data work
    cases tick with
    | run j f state hj guard exec =>
      have go : k.cursor (u.states j) < k.d.len j := by
        simpa [(law.control j _ hj (ok.2 j hj).1).2] using guard
      have active := Bool.eq_false_iff.mpr (fun flag => Nat.ne_of_lt go (done j flag).2)
      exact ⟨_,_,_,.work j f state live (by omega) active guard exec⟩
  have finished := (k.done_iff law data).mpr (by omega)
  have finish (j : Nat) (own : j < h.launched ∨ j = k.d.s ∧ h.launched = k.d.s)
      (todo : h.done j = false) : ∃ t v l, k.Event mem h u r t v l := by
    refine ⟨_,_,_,.control (.complete h j live own todo) ?_⟩
    intro i pending now
    have same : i = j := by
      by_cases eq : i = j
      · exact eq
      simp [Pool.finish,eq,pending] at now
    exact finished i (by omega)
  cases caller : h.done k.d.s with
  | false => exact finish k.d.s (Or.inr ⟨rfl,full⟩) caller
  | true =>
    by_cases waiting : h.joined < h.launched
    · cases next : h.done h.joined with
      | false => exact finish h.joined (Or.inl waiting) next
      | true => exact ⟨_,_,_,.control (.join h live caller waiting next) (by intro i no yes; simp [no] at yes)⟩
    · exact ⟨_,_,_,.control (.close h live caller (by omega)) (by intro i no yes; simp [no] at yes)⟩

private def tally (done : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally done n + if done n then 1 else 0

private theorem tally_le (done : Nat → Bool) (n : Nat) : tally done n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally]; split <;> omega

private theorem tally_inc (h : Pool) (j : Nat) (todo : h.done j = false) (n : Nat) :
    tally (h.finish j).done n = tally h.done n + if j < n then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih]
    by_cases eq : n = j
    · subst n
      simp [Pool.finish,todo]
    simp only [Pool.finish,if_neg eq]
    split <;> split <;> split <;> omega

-- Every abstract event spends exactly one unit of a bounded budget.
-- This does not bound real-world delays inside an OS operation.
def spent (h : Pool) (r : Nat) :=
  h.launched + h.joined + tally h.done (k.d.s+1) + r + if h.closed then 1 else 0

theorem event_cost (hist : k.History mem h u r) (event : k.Event mem h u r t v l) :
    k.spent t l = k.spent h r + 1 := by
  have bound := (life_safe _ _ _ (k.projects hist).1).2.1
  cases event with
  | work => simp [spent]; omega
  | control op ready =>
    cases op with
    | launch => simp [spent]; omega
    | join => simp [spent]; omega
    | close live => simp [spent,live]
    | complete j live own todo =>
      have inc := tally_inc h j todo (k.d.s+1)
      rw [if_pos (show j < k.d.s+1 by omega)] at inc
      simp only [spent,inc]
      simp [Pool.finish,live]
      omega

theorem event_bound (law : k.Laws) (hist : k.History mem h u r) :
    k.spent h r ≤ k.d.n + 3*k.d.s + 2 := by
  obtain ⟨pool,data,_⟩ := k.projects hist
  obtain ⟨a,b,_⟩ := life_safe _ _ _ pool
  have := (k.invariants law data).2
  have := tally_le h.done (k.d.s+1)
  unfold spent
  split <;> omega

theorem closable (law : k.Laws) (mem : Bool) (jobs : mem = false → k.d.s = 0) :
    ∃ h u, k.History mem h u k.d.n ∧ h.closed = true := by
  have build (m : Nat) : ∃ h u r, k.History mem h u r ∧ (h.closed = true ∨ m ≤ k.spent h r) := by
    induction m with
    | zero => exact ⟨_,_,_,.start,Or.inr (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨h,u,r,hist,ok⟩ := ih
      cases live : h.closed with
      | true => exact ⟨h,u,r,hist,Or.inl live⟩
      | false =>
        obtain ⟨t,v,l,event⟩ := k.history_progress law jobs hist live
        have cost := k.event_cost hist event
        simp [live] at ok
        exact ⟨t,v,l,.next hist event,Or.inr (by omega)⟩
  obtain ⟨h,u,r,hist,ok⟩ := build (k.d.n + 3*k.d.s + 3)
  have bound := k.event_bound law hist
  have halt : h.closed = true := ok.resolve_right (by omega)
  have ticks := (k.done_iff law (k.projects hist).2.1).mp (k.history_closed hist halt).1
  subst r
  exact ⟨h,u,hist,halt⟩

end FJ.Kernel

namespace FJ.Kernel

-- While the caller is joining children, later children may still be running.
-- The accumulator only uses the caller's completed result and the joined prefix.
theorem joined_total (k : Kernel) (law : k.Laws) {mem : Bool} {h : Pool} {u : k.World} {r : Nat}
    (hist : k.History mem h u r) (caller : h.done k.d.s = true) :
    k.total u h.joined = k.prefixSum k.d.n - k.prefixSum (k.d.lo k.d.s) +
      k.prefixSum (k.d.lo h.joined) ∧ k.total u h.joined ≤ k.d.n := by
  obtain ⟨reach,tr,finished⟩ := k.projects hist
  obtain ⟨a,b,_,_,used,_⟩ := life_safe _ _ _ reach
  have js := Nat.le_trans a b
  have inv := (k.invariants law tr).1
  let v := fun j => k.prefixSum (k.d.hi j) - k.prefixSum (k.d.lo j)
  have final (j : Nat) (done : h.done j = true) : k.result (u.states j) = v j := by
    obtain ⟨ok,atEnd⟩ := finished j done
    exact law.returned j _ ok (inv.2 _ ok).1 atEnd
  have eq (j : Nat) (le : j ≤ h.joined) : k.total u j = fold v k.d.s j := by
    induction j with
    | zero => exact final _ caller
    | succ j ih =>
      change k.total u j + k.result (u.states j) = fold v k.d.s j + v j
      rw [ih (by omega),final _ (used _ le)]
  rw [eq _ (Nat.le_refl _)]
  have each (j : Nat) (_ : j ≤ k.d.s) :
      v j = k.prefixSum (stop k.d.n k.d.w k.d.s j) - k.prefixSum (start k.d.n k.d.w j) := rfl
  exact ⟨fold_prefix law.base law.mono each js,
    (reduction k.d.width_ok k.d.spawned law.base law.mono law.bounded each).2 _ js⟩

-- Every active child has a unique outstanding handle backed by live job storage.
theorem live_child (k : Kernel) {mem : Bool} {h : Pool} {u : k.World} {r j : Nat}
    (hist : k.History mem h u r) (child : j < h.launched) (active : h.done j = false) :
    h.allocated mem = true ∧ h.joined ≤ j ∧ j < k.d.s := by
  have reach := (k.projects hist).1
  obtain ⟨_,b,no,_,used,_⟩ := life_safe _ _ _ reach
  have openPool : h.closed = false := by
    cases done : h.closed with
    | false => rfl
    | true =>
      have finished := (released reach done).2.2.1 j (by omega)
      simp [active] at finished
  have allocated : mem = true := by
    cases m : mem with
    | false => have := no m; omega
    | true => rfl
  refine ⟨by simp [Pool.allocated,allocated,openPool],?_,by omega⟩
  exact Nat.le_of_not_gt fun lt => Bool.noConfusion (active.symm.trans (used _ lt))

end FJ.Kernel

namespace FJ.Kernel
open CL

private theorem two_puts (b : Buf) (i j a c : Nat) (diff : i ≠ j) :
    (b.put i a).put j c = (b.put j c).put i a := by
  unfold Buf.put
  congr 1
  funext x
  by_cases same : x = i
  · simp [same,diff]
  · simp [same]

-- For any two enabled lanes, either order of the next two writes gives
-- exactly the same shared buffer and private states, including unfinished work.
theorem commute (k : Kernel) {u : k.World} {i j : Nat} (v w : k.S)
    (hi : i ≤ k.d.s) (hj : j ≤ k.d.s) (different : i ≠ j)
    (ai : k.cursor (u.states i) < k.d.len i) (aj : k.cursor (u.states j) < k.d.len j) :
    k.write (k.write u i v) j w = k.write (k.write u j w) i v := by
  have sep := exclusive k.d hi hj ai aj different
  simp only [write, if_neg different, if_neg (Ne.symm different)]
  congr 1
  · funext x
    by_cases same : x = i
    · simp [same,different]
    · simp [same]
  · exact two_puts _ _ _ _ _ sep

theorem diamond (k : Kernel) (law : k.Laws) {u : k.World} (ok : k.coherent u)
    {i j : Nat} (hi : i ≤ k.d.s) (hj : j ≤ k.d.s) (different : i ≠ j)
    (ai : k.cursor (u.states i) < k.d.len i) (aj : k.cursor (u.states j) < k.d.len j)
    (f g : Nat) :
    ∃ v w t, k.Tick u (k.write u i v) ∧ k.Tick u (k.write u j w) ∧
      t = k.write (k.write u i v) j w ∧ t = k.write (k.write u j w) i v ∧
      k.Tick (k.write u i v) t ∧ k.Tick (k.write u j w) t ∧
      k.step f (u.states i) = some (v,none) ∧ k.step g (u.states j) = some (w,none) := by
  obtain ⟨gi,v,vi⟩ := k.enabled law ok hi ai f
  obtain ⟨gj,w,wj⟩ := k.enabled law ok hj aj g
  have e := k.commute v w hi hj different ai aj
  refine ⟨v,w,_,.run _ i f v hi gi vi,.run _ j g w hj gj wj,rfl,e,?_,?_,vi,wj⟩
  · exact .run _ j g w hj (by simpa [write,Ne.symm different] using gj)
      (by simpa [write,Ne.symm different] using wj)
  · rw [e]
    exact .run _ i f v hi (by simpa [write,different] using gi)
      (by simpa [write,different] using vi)
end FJ.Kernel

-- Append after the checked worker and scheduler definitions.
namespace FJ.BadSchedules

-- Ten words, four lanes. Creation of child 1 fails after child 0
-- starts. A later true permission must not restart the launch loop.
def fallback : Layout :=
  ⟨10, width 10 4, plan 10 4 true (fun j => j != 1), by decide, by decide⟩

def one : Pool := {Pool.initial with launched := 1}
def two : Pool := {Pool.initial with launched := 2}

theorem retry_after_denial :
    Reach fallback.s true one ∧ ¬ Reach fallback.s true two := by
  refine ⟨.next .start (.launch _ rfl rfl (by decide)), ?_⟩
  intro r
  exact (by decide : ¬ two.launched ≤ fallback.s) (life_safe _ _ _ r).2.1

theorem launch_without_storage :
    ¬ Reach 1 (hasJobs 10 4 false) one := by
  intro r
  exact (by decide : one.launched ≠ 0) ((life_safe _ _ _ r).2.2.1 rfl)

-- Both completions are legitimate in the pool model. Joining the next
-- handle is still illegal because child 0 has not completed.
def waiting : Pool := (two.finish 1).finish 2

theorem join_unfinished :
    Reach 2 true waiting ∧ ¬ Reach 2 true {waiting with joined := 1} := by
  have a : Reach 2 true one := .next .start (.launch _ rfl rfl (by decide))
  have b : Reach 2 true two := .next a (.launch _ rfl rfl (by decide))
  have c := b.next (.complete _ 1 rfl (.inl (by decide)) rfl)
  refine ⟨c.next (.complete _ 2 rfl (.inr ⟨rfl,rfl⟩) rfl), ?_⟩
  intro r
  exact Bool.noConfusion ((life_safe _ _ _ r).2.2.2.2.1 0 (by decide))

-- Even when every lane has finished, freeing before join is invalid.
theorem free_before_join :
    Reach 2 true (waiting.finish 0) ∧ ¬ Reach 2 true {waiting.finish 0 with closed := true} := by
  refine ⟨join_unfinished.1.next (.complete _ 0 rfl (.inl (by decide)) rfl), ?_⟩
  intro r
  exact (by decide : (0 : Nat) ≠ 2) (released r rfl).2.1

theorem work_before_launch (k : Kernel) (cfg : k.d = fallback) (u : k.World) :
    ¬ k.Event true Pool.initial k.initial 0 Pool.initial u 1 := by
  intro ev
  cases ev with
  | work j f v live launched =>
    rw [cfg] at launched
    change j < 0 ∨ j = 1 ∧ 0 = 1 at launched
    omega

-- The pool alone permits this completion. The coupled machine must
-- reject a worker publishing its result with all three writes pending.
theorem publish_without_work (k : Kernel) (law : k.Laws) (cfg : k.d = fallback) :
    Reach fallback.s true (one.finish 0) ∧ ¬ k.History true (one.finish 0) k.initial 0 := by
  refine ⟨retry_after_denial.1.next (.complete _ 0 rfl (.inl (by decide)) rfl), ?_⟩
  intro hist
  have ready := (k.projects hist).2.2 0 rfl
  have empty := (law.initial 0 ready.1).2
  have len : k.d.len 0 = 0 := ready.2.symm.trans empty
  rw [cfg] at len
  exact (by decide : fallback.len 0 ≠ 0) len

-- If every word clips, each segment contributes its length. Starting
-- the caller at the old final cut skips five hits. Restarting from
-- zero counts the child's three hits twice.
def hits (callerStart : Nat) : Nat :=
  fold (fun j => if j = fallback.s then fallback.n - callerStart else fallback.len j)
    fallback.s fallback.s

theorem wrong_tail :
    hits (fallback.lo fallback.s) = 10 ∧
    hits (fallback.lo (fallback.w - 1)) = 5 ∧ hits 0 = 13 := by decide

end FJ.BadSchedules

#print axioms FJ.BadSchedules.retry_after_denial
#print axioms FJ.BadSchedules.launch_without_storage
#print axioms FJ.BadSchedules.join_unfinished
#print axioms FJ.BadSchedules.free_before_join
#print axioms FJ.BadSchedules.work_before_launch
#print axioms FJ.BadSchedules.publish_without_work
#print axioms FJ.BadSchedules.wrong_tail
