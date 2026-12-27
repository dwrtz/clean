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
