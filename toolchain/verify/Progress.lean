import Std

/-!
Control effects of a bounded parser. Each dynamic test may choose either
outcome independently. A successful primitive consumes its exact byte width.
The input length stays fixed. Useful bounds must hold for every choice of
token matches, loop guards and alternative branches, including malformed input.
-/
namespace CLean.Progress

inductive Stmt where
  | nop
  | eat (width : Nat)
  | seq (p q : Stmt)
  | alt (p q : Stmt)
  | loop (body : Stmt)
  | call
  deriving Repr, DecidableEq

/-- Calls promise no progress to their callers. This makes the check local
    even if the callee can accept an empty expression. -/
def Stmt.minimum : Stmt → Nat
  | .eat k => k
  | .seq p q => p.minimum + q.minimum
  | .alt p q => min p.minimum q.minimum
  | .nop | .loop _ | .call => 0

def Stmt.safe : Stmt → Bool
  | .eat k => decide (0 < k)
  | .seq p q | .alt p q => p.safe && q.safe
  | .loop body => body.safe && decide (0 < body.minimum)
  | .nop | .call => true

/-- A path identifies a *dynamic* occurrence of a test. Sequence gives
    each side its own subtree. Repeating a loop gets a fresh subtree too. -/
abbrev Oracle := List Bool → Bool

def left (o : Oracle) : Oracle := fun path => o (false :: path)
def right (o : Oracle) : Oracle := fun path => o (true :: path)

private abbrev Result (size pos k : Nat) :=
  Option { last : Nat // pos + k ≤ last ∧ last ≤ size }

private abbrev Runner (size k : Nat) := Oracle → (pos : Nat) → Result size pos k

private def stay (size pos : Nat) : Result size pos 0 :=
  if h : pos ≤ size then some ⟨pos, by omega⟩ else none

private def weaken {size pos k j : Nat} (h : j ≤ k) : Result size pos k → Result size pos j
  | none => none
  | some ⟨last, _⟩ => some ⟨last, by omega⟩

/-- Each back edge strictly decreases the input suffix, independently of
    the recursion budget. A zero minimum is a static error. -/
private def repeatBody {size k : Nat} (body : Runner size k) (o : Oracle) (pos : Nat) :
    Result size pos 0 :=
  if 0 < k then
    if o [] then
      match body (left o) pos with
      | none => none
      | some ⟨mid, _⟩ =>
        match repeatBody body (right o) mid with
        | none => none
        | some ⟨last, _⟩ => some ⟨last, by omega⟩
    else stay size pos
  else none
termination_by size - pos
decreasing_by omega

private def eval {size : Nat} (recur : Runner size 0) :
    (p : Stmt) → Runner size p.minimum
  | .nop, _, pos => stay size pos
  | .eat k, o, pos =>
    if h : o [] = true ∧ 0 < k ∧ pos + k ≤ size then
      some ⟨pos + k, Nat.le_refl _, h.2.2⟩
    else none
  | .seq p q, o, pos =>
    match eval recur p (left o) pos with
    | none => none
    | some ⟨mid, _⟩ =>
      match eval recur q (right o) mid with
      | none => none
      | some ⟨last, _⟩ => some ⟨last, by simp only [Stmt.minimum]; omega⟩
  | .alt p q, o, pos =>
    if o [] then weaken (Nat.min_le_left _ _) (eval recur p (left o) pos)
    else weaken (Nat.min_le_right _ _) (eval recur q (right o) pos)
  | .loop body, o, pos => repeatBody (eval recur body) o pos
  | .call, o, pos => recur o pos

/-- Structural recursion on the statement tree handles sequencing and
    branches. Only a recursive grammar call spends one unit of depth. -/
private def exec (size : Nat) (expr : Stmt) : Nat → (p : Stmt) → Runner size p.minimum
  | 0 => eval (fun _ _ => none)
  | fuel + 1 => eval (fun o pos => weaken (Nat.zero_le _) (exec size expr fuel expr o pos))

def run (oracle : Oracle) (size : Nat) (expr : Stmt) (fuel : Nat) (p : Stmt)
    (pos : Nat) : Option Nat :=
  (exec size expr fuel p oracle pos).map Subtype.val

variable {oracle : Oracle} {size fuel pos last : Nat} {expr p q : Stmt}

theorem run_bound (h : run oracle size expr fuel p pos = some last) :
    pos + p.minimum ≤ last ∧ last ≤ size := by
  obtain ⟨result, _, eq⟩ := Option.map_eq_some_iff.mp h
  exact eq ▸ result.property

theorem loop_progress (hs : (Stmt.loop p).safe = true)
    (h : run oracle size expr fuel p pos = some last) :
    pos < last ∧ last ≤ size ∧ size - last < size - pos := by
  have m := run_bound h
  simp [Stmt.safe] at hs
  omega

theorem call_zero : run oracle size expr 0 .call pos = none := by rfl

theorem run_call :
    run oracle size expr (fuel+1) .call pos = run oracle size expr fuel expr pos := by
  simp only [run, exec, eval]
  cases exec size expr fuel expr oracle pos <;> rfl

theorem call_progress (hpos : 0 < expr.minimum)
    (h : run oracle size expr fuel .call pos = some last) :
    pos < last ∧ last ≤ size := by
  cases fuel with
  | zero => rw [call_zero] at h; contradiction
  | succ fuel =>
    rw [run_call] at h
    have m := run_bound h
    omega

private def invoke (size : Nat) (expr : Stmt) : Nat → Runner size 0
  | 0, _, _ => none
  | fuel + 1, o, i => weaken (Nat.zero_le _) (exec size expr fuel expr o i)

private theorem exec_eq (size : Nat) (expr : Stmt) (fuel : Nat) :
    exec size expr fuel = eval (invoke size expr fuel) := by
  cases fuel <;> rfl

theorem run_nop : run oracle size expr fuel .nop pos =
    if pos ≤ size then some pos else none := by
  simp only [run, exec_eq, eval, stay]
  split <;> rfl

theorem run_eat (k : Nat) : run oracle size expr fuel (.eat k) pos =
    if oracle [] = true ∧ 0 < k ∧ pos + k ≤ size then some (pos + k) else none := by
  simp only [run, exec_eq, eval]
  split <;> rfl

theorem run_seq : run oracle size expr fuel (.seq p q) pos =
    (run (left oracle) size expr fuel p pos).bind
      (fun mid => run (right oracle) size expr fuel q mid) := by
  simp only [run, exec_eq, eval]
  cases eval (invoke size expr fuel) p (left oracle) pos with
  | none => rfl
  | some mid =>
    obtain ⟨mid, hmid⟩ := mid
    simp only [Option.map_some, Option.bind_some]
    cases eval (invoke size expr fuel) q (right oracle) mid <;> rfl

theorem run_alt : run oracle size expr fuel (.alt p q) pos =
    if oracle [] then run (left oracle) size expr fuel p pos
    else run (right oracle) size expr fuel q pos := by
  simp only [run, exec_eq, eval]
  split
  · cases eval (invoke size expr fuel) p (left oracle) pos <;> rfl
  · cases eval (invoke size expr fuel) q (right oracle) pos <;> rfl

/-- With a statically verified body, the executable loop obeys the usual
    while equation. There is no dynamic stall test or artificial trip cap. -/
theorem run_loop (hs : (Stmt.loop p).safe = true) :
    run oracle size expr fuel (.loop p) pos =
      if oracle [] then
        (run (left oracle) size expr fuel p pos).bind
          (fun mid => run (right oracle) size expr fuel (.loop p) mid)
      else run oracle size expr fuel .nop pos := by
  simp [Stmt.safe] at hs
  simp only [run, exec_eq, eval]
  rw [repeatBody, if_pos hs.2]
  split
  · cases eval (invoke size expr fuel) p (left oracle) pos with
    | none => rfl
    | some mid =>
      obtain ⟨mid, hmid⟩ := mid
      simp only [Option.map_some, Option.bind_some]
      cases repeatBody (eval (invoke size expr fuel) p) (right oracle) mid <;> rfl
  · rfl


/-- Any completed prefix of a loop, including iterations executed before
    a later rejection. Each successful trip may take an independent path. -/
inductive Trips (size : Nat) (expr : Stmt) (fuel : Nat) (p : Stmt) :
    Nat → Nat → Nat → Prop where
  | zero {pos} (ok : pos ≤ size) : Trips size expr fuel p pos pos 0
  | more {pos mid last n} {o : Oracle}
      (first : run o size expr fuel p pos = some mid)
      (tail : Trips size expr fuel p mid last n) :
      Trips size expr fuel p pos last (n+1)

theorem prefix_bound {n : Nat} (hs : (Stmt.loop p).safe = true)
    (steps : Trips size expr fuel p pos last n) :
    pos + n * p.minimum ≤ last ∧ last ≤ size ∧ n ≤ size - pos := by
  induction steps with
  | zero ok => simp [ok]
  | more first _ ih =>
    have h := run_bound first
    have h' := loop_progress hs first
    rw [Nat.succ_mul]
    omega

theorem run_iterations (hs : (Stmt.loop p).safe = true)
    (h : run oracle size expr fuel (.loop p) pos = some last) :
    ∃ n, Trips size expr fuel p pos last n ∧ n ≤ size - pos := by
  induction rem : size - pos using Nat.strongRecOn generalizing oracle pos with
  | ind _ ih =>
    rw [run_loop hs] at h
    split at h
    · obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp h
      have decrease := (loop_progress hs first).2.2
      rw [rem] at decrease
      obtain ⟨n, steps, _⟩ := ih _ decrease rest rfl
      have all := Trips.more first steps
      exact ⟨n+1, all, rem ▸ (prefix_bound hs all).2.2⟩
    · rw [run_nop] at h
      split at h
      next ok =>
        cases h
        exact ⟨0, .zero ok, Nat.zero_le _⟩
      next => contradiction

end CLean.Progress
