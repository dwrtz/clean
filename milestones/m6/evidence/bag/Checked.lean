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
  f_len : Nat

namespace F_bag_insert
structure Args where
  p_b : Obj
  p_x : Nat
def valid (a : Args) : Prop := a.p_b.f_data.ok ∧ a.p_b.f_cap ≤ maxWord ∧ a.p_b.f_len ≤ maxWord ∧ a.p_x ≤ maxWord
end F_bag_insert

namespace F_bag_erase
structure Args where
  p_b : Obj
  p_i : Nat
def valid (a : Args) : Prop := a.p_b.f_data.ok ∧ a.p_b.f_cap ≤ maxWord ∧ a.p_b.f_len ≤ maxWord ∧ a.p_i ≤ maxWord
end F_bag_erase

namespace F_bag_clear
structure Args where
  p_b : Obj
def valid (a : Args) : Prop := a.p_b.f_data.ok ∧ a.p_b.f_cap ≤ maxWord ∧ a.p_b.f_len ≤ maxWord
end F_bag_clear

namespace F_bag_peek
structure Args where
  p_b : Obj
  p_i : Nat
  p_out : CL.Buf
def valid (a : Args) : Prop := a.p_b.f_data.ok ∧ a.p_b.f_cap ≤ maxWord ∧ a.p_b.f_len ≤ maxWord ∧ a.p_i ≤ maxWord ∧ a.p_out.ok
end F_bag_peek

-- A fixed-capacity bag has a live prefix. Unused words in the backing
-- allocation are outside its contents but still part of the exact state.
def fits (b : Obj) : Prop :=
  b.f_len ≤ b.f_cap ∧ b.f_cap ≤ b.f_data.size

def hit (value query : Nat) : Nat := if value = query then 1 else 0

def tally (buf : Buf) (query : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally buf query n + hit (buf.data n) query

def count (b : Obj) (query : Nat) : Nat := tally b.f_data query b.f_len

-- A nonempty bag with a duplicate and one free slot.
def sample : Obj := ⟨⟨3, fun _ => 7⟩, 3, 2⟩

namespace F_bag_insert

def pre (a : Args) : Prop := fits a.p_b

def inserted (a : Args) : Args :=
  {a with p_b := {a.p_b with
    f_data := a.p_b.f_data.put a.p_b.f_len a.p_x
    f_len := a.p_b.f_len + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_b.f_len ≥ a.p_b.f_cap then r = false ∧ t = a
  else r = true ∧ t = inserted a ∧
    ∀ x, count t.p_b x = count a.p_b x + hit a.p_x x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 9⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_insert

namespace F_bag_erase

def pre (a : Args) : Prop := fits a.p_b

def erased (a : Args) : Args :=
  let last := a.p_b.f_len - 1
  {a with p_b := {a.p_b with
    f_data := a.p_b.f_data.put a.p_i (a.p_b.f_data.data last)
    f_len := last}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_i ≥ a.p_b.f_len then r = false ∧ t = a
  else r = true ∧ t = erased a ∧
    ∀ x, count t.p_b x + hit (a.p_b.f_data.data a.p_i) x = count a.p_b x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 0⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_erase

namespace F_bag_clear

def pre (a : Args) : Prop := fits a.p_b

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ r = true ∧ t = ⟨{a.p_b with f_len := 0}⟩ ∧
    ∀ x, count t.p_b x = 0

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_clear

namespace F_bag_peek

def pre (a : Args) : Prop := fits a.p_b ∧ 0 < a.p_out.size

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_i ≥ a.p_b.f_len then r = false ∧ t = a
  else r = true ∧ t = {a with p_out := a.p_out.put 0 (a.p_b.f_data.data a.p_i)}

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 1, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_peek

namespace F_bag_insert
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_b.f_len)) (CL.get (fun s : State => s.a.p_b.f_cap))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_b.f_data) (fun (s : State) x => {s with a := {s.a with p_b := {s.a.p_b with f_data := x}}}) (CL.get (fun s : State => s.a.p_b.f_len)) (CL.get (fun s : State => s.a.p_x)))
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_b := {s.a.p_b with f_len := x}}}) (CL.add (CL.get (fun s : State => s.a.p_b.f_len)) (CL.lit (1 : Nat))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_bag_insert

namespace F_bag_erase
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_i)) (CL.get (fun s : State => s.a.p_b.f_len))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_b := {s.a.p_b with f_len := x}}}) (CL.sub (CL.get (fun s : State => s.a.p_b.f_len)) (CL.lit (1 : Nat))))
    (CL.seq (CL.store (fun s : State => s.a.p_b.f_data) (fun (s : State) x => {s with a := {s.a with p_b := {s.a.p_b with f_data := x}}}) (CL.get (fun s : State => s.a.p_i)) (CL.load (fun s : State => s.a.p_b.f_data) (CL.get (fun s : State => s.a.p_b.f_len))))
    (CL.ret (CL.lit (true : Bool))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_bag_erase

namespace F_bag_clear
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_b := {s.a.p_b with f_len := x}}}) (CL.lit (0 : Nat)))
    (CL.ret (CL.lit (true : Bool))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_bag_clear

namespace F_bag_peek
structure State where
  a : Args
def init (a : Args) : State := ⟨a⟩
def body : CL.Cmd State Bool :=
  (CL.seq (CL.branch (CL.ge (CL.get (fun s : State => s.a.p_i)) (CL.get (fun s : State => s.a.p_b.f_len))) (CL.ret (CL.lit (false : Bool))) CL.skip)
    (CL.seq (CL.store (fun s : State => s.a.p_out) (fun (s : State) x => {s with a := {s.a with p_out := x}}) (CL.lit (0 : Nat)) (CL.load (fun s : State => s.a.p_b.f_data) (CL.get (fun s : State => s.a.p_i))))
    (CL.ret (CL.lit (true : Bool)))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_bag_peek

-- Overwriting a slot beyond the counted prefix cannot change the count.
theorem outside (b : Buf) (i y x n : Nat) (after : n ≤ i) :
    tally (b.put i y) x n = tally b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih (by omega), Buf.put_other _ _ _ _ (by omega)]

-- In a counted prefix a write exchanges one occurrence, even if the old
-- and new values coincide.
theorem replace_count (b : Buf) (i y x n : Nat) (inside : i < n) :
    tally (b.put i y) x n + hit (b.data i) x = tally b x n + hit y x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tally, tally]
    by_cases h : i = n
    · subst i
      rw [outside _ _ _ _ _ (by omega), Buf.put_same]
      omega
    · rw [Buf.put_other _ _ _ _ (by omega)]
      have := ih (by omega)
      omega

theorem erase_count (b : Buf) (i x n : Nat) (inside : i < n) :
    tally (b.put i (b.data (n-1))) x (n-1) + hit (b.data i) x = tally b x n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one, tally]
    by_cases h : i = n
    · subst i
      rw [outside _ _ _ _ _ (by omega)]
    · exact replace_count _ _ _ _ _ (by omega)

namespace F_bag_insert

theorem proved : Claim := by
  intro a legal room
  by_cases full : a.p_b.f_len ≥ a.p_b.f_cap
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, full]
    · simp [full, init]
  have size := room.2
  have cap := legal.2.1
  have index : a.p_b.f_len < a.p_b.f_data.size := by omega
  have fitsWord : a.p_b.f_len + 1 ≤ maxWord := by omega
  refine ⟨0, ⟨inserted a⟩, true, ?_, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.assign,
      CL.ret, CL.lit, CL.add, full, index, fitsWord, inserted]
  · exact ⟨Buf.ok_put legal.1 _ legal.2.2.2, cap, fitsWord, legal.2.2.2⟩
  · exact ⟨Nat.lt_of_not_ge full, size⟩
  · rw [if_neg full]
    refine ⟨rfl, rfl, fun x => ?_⟩
    simp [count, inserted, tally, outside, Buf.put_same]

end F_bag_insert

namespace F_bag_erase

theorem proved : Claim := by
  intro a legal room
  by_cases past : a.p_i ≥ a.p_b.f_len
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, past]
    · simp [past, init]
  have size := room.2
  have bounds := room.1
  have len := legal.2.2.1
  have pos : 1 ≤ a.p_b.f_len := by omega
  have src : a.p_b.f_len - 1 < a.p_b.f_data.size := by omega
  have dst : a.p_i < a.p_b.f_data.size := by omega
  refine ⟨0, ⟨erased a⟩, true, ?_, ?_, ?_, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.assign,
      CL.ret, CL.lit, CL.sub, CL.load, past, src, dst, pos, erased]
  · exact ⟨Buf.ok_put legal.1 _ (legal.1.2 _ src), legal.2.1,
      Nat.le_trans (Nat.sub_le _ _) len, legal.2.2.2⟩
  · exact ⟨Nat.le_trans (Nat.sub_le _ _) bounds, size⟩
  · rw [if_neg past]
    exact ⟨rfl, rfl, fun x => erase_count _ _ x _ (Nat.lt_of_not_ge past)⟩

end F_bag_erase

namespace F_bag_clear

theorem proved : Claim := by
  intro a legal room
  refine ⟨0, ⟨⟨{a.p_b with f_len := 0}⟩⟩, true, rfl, ?_, ?_, rfl, rfl, fun _ => rfl⟩
  · exact ⟨legal.1, legal.2.1, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, room.2⟩

end F_bag_clear

namespace F_bag_peek

theorem proved : Claim := by
  intro a legal room
  by_cases past : a.p_i ≥ a.p_b.f_len
  · refine ⟨0, init a, false, ?_, legal, room, ?_⟩
    · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.ret, CL.lit, past]
    · simp [past, init]
  have size := room.1.2
  have bounds := room.1.1
  have dst := room.2
  have src : a.p_i < a.p_b.f_data.size := by omega
  refine ⟨0, ⟨{a with p_out := a.p_out.put 0 (a.p_b.f_data.data a.p_i)}⟩, true, ?_,
    ?_, ⟨room.1, dst⟩, ?_⟩
  · simp [body, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.store, CL.load,
      CL.ret, CL.lit, past, src, dst]
  · exact ⟨legal.1, legal.2.1, legal.2.2.1, legal.2.2.2.1,
      Buf.ok_put legal.2.2.2.2 0 (legal.1.2 _ src)⟩
  · simp [past]

end F_bag_peek

theorem checked_bag_insert : F_bag_insert.Claim := F_bag_insert.proved
theorem possible_bag_insert : ∃ a : F_bag_insert.Args, F_bag_insert.valid a ∧ F_bag_insert.pre a := F_bag_insert.witness
#print axioms checked_bag_insert
#print axioms possible_bag_insert
theorem checked_bag_erase : F_bag_erase.Claim := F_bag_erase.proved
theorem possible_bag_erase : ∃ a : F_bag_erase.Args, F_bag_erase.valid a ∧ F_bag_erase.pre a := F_bag_erase.witness
#print axioms checked_bag_erase
#print axioms possible_bag_erase
theorem checked_bag_clear : F_bag_clear.Claim := F_bag_clear.proved
theorem possible_bag_clear : ∃ a : F_bag_clear.Args, F_bag_clear.valid a ∧ F_bag_clear.pre a := F_bag_clear.witness
#print axioms checked_bag_clear
#print axioms possible_bag_clear
theorem checked_bag_peek : F_bag_peek.Claim := F_bag_peek.proved
theorem possible_bag_peek : ∃ a : F_bag_peek.Args, F_bag_peek.valid a ∧ F_bag_peek.pre a := F_bag_peek.witness
#print axioms checked_bag_peek
#print axioms possible_bag_peek
end Project
