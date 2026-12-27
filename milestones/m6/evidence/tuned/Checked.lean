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

namespace F_lower_bound
structure Args where
  p_keys : CL.Buf
  p_n : Nat
  p_x : Nat
def valid (a : Args) : Prop := a.p_keys.ok ∧ a.p_n ≤ maxWord ∧ a.p_x ≤ maxWord
end F_lower_bound

namespace F_lower_bound

def pre (a : Args) : Prop :=
  a.p_n ≤ a.p_keys.size ∧
  ∀ i j, i ≤ j → j < a.p_n → a.p_keys.data i ≤ a.p_keys.data j

def post (a t : Args) (r : Nat) : Prop :=
  t = a ∧ r ≤ a.p_n ∧
  (∀ i, i < r → a.p_keys.data i < a.p_x) ∧
  (∀ i, r ≤ i → i < a.p_n → a.p_x ≤ a.p_keys.data i)

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  exact ⟨⟨⟨4, fun _ => 7⟩, 4, 7⟩, by simp [valid, pre, maxWord, CL.Buf.ok]⟩

end F_lower_bound

namespace F_lower_bound
structure State where
  a : Args
  v_i : Nat
  v_lo : Nat
  v_hi : Nat
  v_mid : Nat
def init (a : Args) : State := ⟨a, 0, 0, 0, 0⟩
def cond1 : CL.Expr State Bool := (CL.both (CL.lt (CL.get (fun s : State => s.v_i)) (CL.get (fun s : State => s.a.p_n))) (CL.lt (CL.load (fun s : State => s.a.p_keys) (CL.get (fun s : State => s.v_i))) (CL.get (fun s : State => s.a.p_x))))
def step1 : CL.Cmd State Nat := (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.add (CL.get (fun s : State => s.v_i)) (CL.lit (1 : Nat))))
def cond2 : CL.Expr State Bool := (CL.lt (CL.get (fun s : State => s.v_lo)) (CL.get (fun s : State => s.v_hi)))
def step2 : CL.Cmd State Nat := (CL.seq (CL.assign (fun (s : State) x => {s with v_mid := x}) (CL.add (CL.get (fun s : State => s.v_lo)) (CL.udiv (CL.sub (CL.get (fun s : State => s.v_hi)) (CL.get (fun s : State => s.v_lo))) (CL.lit (2 : Nat)))))
    (CL.branch (CL.lt (CL.load (fun s : State => s.a.p_keys) (CL.get (fun s : State => s.v_mid))) (CL.get (fun s : State => s.a.p_x))) (CL.assign (fun (s : State) x => {s with v_lo := x}) (CL.add (CL.get (fun s : State => s.v_mid)) (CL.lit (1 : Nat)))) (CL.assign (fun (s : State) x => {s with v_hi := x}) (CL.get (fun s : State => s.v_mid)))))
def body : CL.Cmd State Nat :=
  (CL.seq (CL.branch (CL.le (CL.get (fun s : State => s.a.p_n)) (CL.lit (64 : Nat))) (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.loop cond1 step1)
    (CL.ret (CL.get (fun s : State => s.v_i))))) CL.skip)
    (CL.seq (CL.assign (fun (s : State) x => {s with v_lo := x}) (CL.lit (0 : Nat)))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_hi := x}) (CL.get (fun s : State => s.a.p_n)))
    (CL.seq (CL.loop cond2 step2)
    (CL.ret (CL.get (fun s : State => s.v_lo)))))))
def Claim : Prop := ∀ s : Args, valid s → pre s →
  CL.Total body (init s) (fun t r => post s t.a r)
end F_lower_bound

namespace F_lower_bound

def scanInv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_i ≤ a.p_n ∧ ∀ j, j < s.v_i → a.p_keys.data j < a.p_x

-- Short-circuit evaluation matters when i = n and n is the buffer length.
theorem guard (a : Args) (h : pre a) (s : State) (hs : scanInv a s) :
    cond1 s = some (decide (s.v_i < a.p_n ∧ a.p_keys.data s.v_i < a.p_x)) := by
  by_cases active : s.v_i < a.p_n
  · have inside := Nat.lt_of_lt_of_le active h.1
    simp [cond1, CL.both, CL.lt, CL.get, CL.load, hs.1, active, inside]
  · simp [cond1, CL.both, CL.lt, CL.get, hs.1, active]


-- Only the half-open interval [lo, hi) remains undecided.
def searchInv (a : Args) (s : State) : Prop :=
  s.a = a ∧ s.v_lo ≤ s.v_hi ∧ s.v_hi ≤ a.p_n ∧
  (∀ i, i < s.v_lo → a.p_keys.data i < a.p_x) ∧
  (∀ i, s.v_hi ≤ i → i < a.p_n → a.p_x ≤ a.p_keys.data i)

-- Both paths implement the same contract for every admissible input.
-- The threshold can affect performance without changing that contract.
private theorem dispatch {s : State} {c : CL.Expr State Bool}
    {left right : CL.Cmd State Nat} {result : State → Nat → Prop}
    (test : ∃ b, c s = some b)
    (scan : CL.Total left s result)
    (search : CL.Total right s result) :
    CL.Total (CL.seq (CL.branch c left CL.skip) right) s result := by
  obtain ⟨choice, h⟩ := test
  cases choice with
  | false =>
    apply CL.total_seq (t := s)
    · intro f
      simp [CL.branch, CL.skip, h]
    · exact search
  | true =>
    obtain ⟨f, t, x, run, ok⟩ := scan
    refine ⟨f, t, x, CL.seq_return ?_, ok⟩
    simp [CL.branch, h, run]

theorem proved : Claim := by
  intro a legal spec
  unfold body
  apply dispatch
  · simp [CL.le, CL.get, CL.lit]
  · have bound := legal.2.1
    apply CL.total_seq (t := init a)
    · intro f
      rfl
    apply CL.total_loop _ _ _ (scanInv a) (fun s => a.p_n - s.v_i)
    · intro s hs
      exact ⟨_, guard a spec s hs⟩
    · intro s hs test f _
      simp [guard a spec s hs] at test
      have safe : s.v_i + 1 ≤ maxWord := Nat.le_trans test.1 bound
      refine ⟨{s with v_i := s.v_i + 1}, ?_, ⟨hs.1, test.1, ?_⟩, ?_⟩
      · simp [step1, CL.assign, CL.add, CL.get, CL.lit, safe]
      · intro j hj
        change j < s.v_i + 1 at hj
        by_cases eq : j = s.v_i
        · exact eq.symm ▸ test.2
        · exact hs.2.2 _ (by omega)
      · change a.p_n - (s.v_i + 1) < a.p_n - s.v_i
        omega
    · intro s hs done f
      simp [guard a spec s hs] at done
      refine ⟨s, s.v_i, rfl, hs.1, hs.2.1, hs.2.2, ?_⟩
      intro j hj hjn
      have inside := Nat.lt_of_le_of_lt hj hjn
      exact Nat.le_trans (done inside) (spec.2 _ _ hj hjn)
    · simp [scanInv, init]
  · obtain ⟨size, sorted⟩ := spec
    have count := legal.2.1
    apply CL.total_seq (t := init a)
    · intro f
      rfl
    apply CL.total_seq (t := ⟨a, 0, 0, a.p_n, 0⟩)
    · intro f
      rfl
    apply CL.total_loop _ _ _ (searchInv a) (fun s => s.v_hi - s.v_lo)
    · intro s _
      simp [cond2, CL.lt, CL.get]
    · intro s state active fuel _
      obtain ⟨same, order, upper, before, after⟩ := state
      simp [cond2, CL.lt, CL.get] at active
      let m := s.v_lo + (s.v_hi - s.v_lo) / 2
      have mid : s.v_lo + (s.v_hi - s.v_lo) / 2 = m := rfl
      have low : s.v_lo ≤ m := by omega
      have high : m < s.v_hi := by omega
      have inside : m < a.p_keys.size := by omega
      have fits : m ≤ maxWord := by omega
      have nextFits : m + 1 ≤ maxWord := by omega
      by_cases below : a.p_keys.data m < a.p_x
      · refine ⟨⟨a, s.v_i, m+1, s.v_hi, m⟩, ?_, ⟨rfl, high, upper, ?_, after⟩, ?_⟩
        · simp [step2, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
            CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below, nextFits]
        · intro i hi
          change i < m + 1 at hi
          exact Nat.lt_of_le_of_lt (sorted i m (by omega) (by omega)) below
        · change s.v_hi - (m + 1) < s.v_hi - s.v_lo
          omega
      · refine ⟨⟨a, s.v_i, s.v_lo, m, m⟩, ?_, ⟨rfl, low, Nat.le_trans (Nat.le_of_lt high) upper, before, ?_⟩, ?_⟩
        · simp [step2, CL.seq, CL.assign, CL.branch, CL.lt, CL.load, CL.get, CL.lit,
            CL.add, CL.udiv, CL.sub, same, order, mid, fits, inside, below]
        · intro i hi hn
          exact Nat.le_trans (Nat.le_of_not_gt below) (sorted m i hi hn)
        · change m - s.v_lo < s.v_hi - s.v_lo
          omega
    · intro s state done fuel
      obtain ⟨same, order, upper, before, after⟩ := state
      simp [cond2, CL.lt, CL.get] at done
      have closed : s.v_lo = s.v_hi := by omega
      rw [← closed] at upper after
      exact ⟨s, s.v_lo, rfl, same, upper, before, after⟩
    · simp [searchInv]
      intros
      omega

end F_lower_bound

theorem checked_lower_bound : F_lower_bound.Claim := F_lower_bound.proved
theorem possible_lower_bound : ∃ a : F_lower_bound.Args, F_lower_bound.valid a ∧ F_lower_bound.pre a := F_lower_bound.witness
#print axioms checked_lower_bound
#print axioms possible_lower_bound
end Project
