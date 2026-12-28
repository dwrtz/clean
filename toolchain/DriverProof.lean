
/- FD and FS come from the actual driver and bootstrap build. Lengths are
   measured in bytes, including the NUL only when explicitly added. The
   host profile has 64-bit size_t and 32-bit unsigned int. -/
namespace CLean.Driver

/-- A run of writes from start through start+last, inclusive. This covers
    each intermediate index, including the final NUL or null pointer. -/
def Slots (start last cap : Nat) : Prop :=
  ∀ i ≤ last, start+i < cap ∧
    ((UInt64.ofNat start) + (UInt64.ofNat i)).toNat = start+i

private theorem slots {start last cap : Nat} (space : start+last < cap) (small : cap ≤ 2^64) :
    Slots start last cap := by
  intro i hi
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

/-- For an accepted ftell result, malloc receives precisely the number of
    bytes needed by fread plus the distinct terminating byte. -/
def Allocation : Prop :=
    (∀ n, (¬ FD.tooBig n ↔ n.toNat ≤ 4*1024*1024) ∧ (¬ FD.tooBig n →
      (FD.allocation n).toNat = n.toNat+1 ∧ Slots 0 n.toNat (FD.allocation n).toNat)) ∧
    (∀ n, ¬ FD.header n ↔ n.toNat ≤ 16384)

theorem allocation : Allocation := by
  constructor
  · intro n
    have guard : ¬ FD.tooBig n ↔ n.toNat ≤ 4*1024*1024 := by
      simp only [FD.tooBig, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat]
      omega
    refine ⟨guard, fun ok => ?_⟩
    have bound := guard.mp ok
    have exactSize : (FD.allocation n).toNat = n.toNat+1 := by
      rw [FD.allocation, UInt64.toNat_add, UInt64.toNat_one]
      omega
    exact ⟨exactSize, slots (by omega) (by omega)⟩
  · intro n
    simp only [FD.header, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat]
    omega

/-- The destination table has 32 independent rows. A row stores both
    names, a slash and a NUL without truncation. The counter advances
    exactly once with a strictly decreasing number of free rows. -/
def Paths : Prop :=
  ∀ count dir file : UInt64,
    (¬ FD.full count ∧ ¬ FD.directory dir ∧ ¬ FD.file file ↔
      count.toNat < 32 ∧ dir.toNat ≤ 1000 ∧ file.toNat ≤ 80) ∧
    (¬ FD.full count → ¬ FD.directory dir → ¬ FD.file file →
      count.toNat < 32 ∧ (FD.next count).toNat = count.toNat + 1 ∧
      (FD.next count).toNat ≤ 32 ∧ 32 - (FD.next count).toNat < 32 - count.toNat ∧
      Slots 0 (dir.toNat+1+file.toNat) 1100)

theorem paths : Paths := by
  intro count dir file
  simp only [FD.full, FD.directory, FD.file, FD.next, ge_iff_le, gt_iff_lt,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_ofNat]
  refine ⟨by omega, fun _ _ _ => ⟨by omega, by omega, by omega, by omega, ?_⟩⟩
  exact slots (by omega) (by decide)

/-- Eight fixed arguments, optionally -include, then the unit, all hosts,
    -o, output and NULL. The FTLC replay replaces the unit and output
    in distinct slots. Admitted file suffixes contain two bytes and NUL. -/
def Arguments : Prop :=
    (∀ hosts, (¬ FD.many hosts ↔ hosts.toNat ≤ 64) ∧
      (¬ FD.many hosts → ∀ unit : Nat, unit = 8 ∨ unit = 9 →
        let out := unit + hosts.toNat + 2
        Slots unit (hosts.toNat+3) 90 ∧ unit < out ∧ out+1 < 90)) ∧
    (∀ len, (¬ FD.short len ↔ 3 ≤ len.toNat) ∧
      (¬ FD.short len → 0 < (FD.suffix len).toNat ∧
        (FD.suffix len).toNat + 2 = len.toNat))

theorem arguments : Arguments := by
  constructor
  · intro hosts
    simp only [FD.many, gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat]
    refine ⟨by omega, fun _ unit _ => ⟨?_, by omega, by omega⟩⟩
    exact slots (by omega) (by decide)
  · intro len
    simp only [FD.short, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat]
    refine ⟨by omega, fun ok => ?_⟩
    have fits : (2 : UInt64) ≤ len := UInt64.le_iff_toNat_le.mpr (by
      simp only [UInt64.toNat_ofNat]
      omega)
    rw [FD.suffix, UInt64.toNat_sub_of_le _ _ fits, show (2 : UInt64).toNat = 2 by decide]
    omega

private theorem room (n cap : UInt64) (h : 4 ≤ cap.toNat) :
    ¬ FS.full n cap ↔ n.toNat + 4 ≤ cap.toNat := by
  have fits : (4 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr h
  simp only [FS.full, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ fits,
    UInt64.toNat_ofNat]
  omega

/-- A bootstrap iteration appends a source only with room for that source
    and the three trailing arguments. Both native link variants admit all
    eight host units. Larger source lists still pass through the same guard. -/
def Bootstrap : Prop :=
    (∀ n, ¬ FS.truncated n ↔ n.toNat + 1 ≤ 256) ∧
    (∀ n cap, 4 ≤ cap.toNat → (¬ FS.full n cap ↔ n.toNat + 4 ≤ cap.toNat) ∧
      (¬ FS.full n cap → Slots n.toNat 3 cap.toNat)) ∧
    (∀ start : Nat, start = 9 ∨ start = 12 → ∀ i : Nat, i < 8 →
      ¬ FS.full (UInt64.ofNat (start+i)) 24)

theorem bootstrap : Bootstrap := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [FS.truncated, ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat]
    omega
  · intro n cap h
    refine ⟨room n cap h, fun ok => ?_⟩
    have := (room n cap h).mp ok
    exact slots (by omega) (Nat.le_of_lt cap.toNat_lt)
  · intro start initial i hi
    apply (room _ 24 (by decide)).mpr
    simp only [UInt64.toNat_ofNat', UInt64.toNat_ofNat]
    omega

namespace Process

/-- The reply interface abstracts POSIX waitpid(child, &status, 0).
    A missing exit code in an obtained status means abnormal completion.
    A wait error supplies no status at all. Stale errno after a successful
    wait has no effect. A zero or unexpected PID is rejected as well. -/
inductive Reply where
  | interrupted
  | error
  | noChange
  | status (pid : Nat) (exitCode : Option UInt8)
  deriving DecidableEq

def Reply.got : Reply → Int
  | .interrupted | .error => -1
  | .noChange => 0
  | .status pid _ => pid

inductive Test where
  | failedFork | retry | otherChild | abnormal | zero

def Test.c : Test → String
  | .failedFork => "child<=0"
  | .retry => "got<0 && errno==EINTR"
  | .otherChild => "got!=child"
  | .abnormal => "!WIFEXITED(status)"
  | .zero => "WEXITSTATUS(status)==0"

/-- An unavailable status or an exit-code read without a normal exit
    is a fault, distinct from a failed process. -/
def Test.eval (child : Int) (reply : Option Reply) : Test → Option Bool
  | .failedFork => some (decide (child ≤ 0))
  | .retry => reply.map fun r => decide (r.got < 0) && decide (r = .interrupted)
  | .otherChild => reply.map fun r => decide (r.got ≠ child)
  | .abnormal => match reply with
    | some (.status _ code) => some code.isNone
    | _ => none
  | .zero => match reply with
    | some (.status _ (some code)) => some (decide (code = 0))
    | _ => none

inductive Command where
  | rejectIf (test : Test)
  | waitWhile (test : Test)
  | result (test : Test)

def program : List Command :=
  [.rejectIf .failedFork, .waitWhile .retry, .rejectIf .otherChild,
   .rejectIf .abnormal, .result .zero]

def Command.c : Command → String
  | .rejectIf test => "    if (" ++ test.c ++ ") return;\n"
  | .waitWhile test =>
      "    int status;\n    pid_t got;\n    do got=waitpid(child,&status,0); while (" ++ test.c ++ ");\n"
  | .result test => "    *ok=" ++ test.c ++ ";\n"

def render (commands : List Command) : String :=
  "#ifndef CLEAN_PROCESS_H\n#define CLEAN_PROCESS_H\n#include <errno.h>\n#include <sys/wait.h>\n\n" ++
  "static void wait_success(pid_t child,int *ok) {\n    *ok=0;\n" ++
  String.join (commands.map Command.c) ++ "}\n#endif\n"

inductive Outcome where
  | fault
  | pending
  | done (ok : Bool) (unused : List Reply)

def poll (child : Int) (test : Test) (resume : Reply → List Reply → Outcome) :
    List Reply → Outcome
  | [] => .pending
  | r::rs =>
    match test.eval child (some r) with
    | none => .fault
    | some true => poll child test resume rs
    | some false => resume r rs

def execute (child : Int) : List Command → Option Reply → List Reply → Outcome
  | [], _, _ => .fault
  | .rejectIf test :: rest, last, xs =>
    match test.eval child last with
    | none => .fault
    | some true => .done false xs
    | some false => execute child rest last xs
  | .waitWhile test :: rest, _, xs =>
    poll child test (fun r => execute child rest (some r)) xs
  | .result test :: _, last, xs =>
    match test.eval child last with
    | none => .fault
    | some ok => .done ok xs

def accepted (child : Int) : Reply → Bool
  | .status pid (some code) => decide ((pid : Int) = child ∧ code = 0)
  | _ => false

/-- For every finite observation prefix, either the helper has returned
    without touching the remaining replies, or every reply was EINTR and
    another wait is needed. No prefix reaches an invalid status read. -/
def expected (child : Int) (xs : List Reply) : Outcome :=
  if child ≤ 0 then .done false xs
  else match xs.dropWhile (fun r => decide (r = .interrupted)) with
    | [] => .pending
    | r::rest => .done (accepted child r) rest

theorem trace (child : Int) (xs : List Reply) :
    execute child program none xs = expected child xs := by
  by_cases bad : child ≤ 0
  · simp [program, execute, Test.eval, bad, expected]
  have neg : -1 ≠ child := by omega
  have zero : 0 ≠ child := by omega
  induction xs with
  | nil => simp [program, execute, Test.eval, bad, expected, poll]
  | cons r xs ih =>
    cases r with
    | interrupted =>
      simpa [program, execute, Test.eval, bad, expected, poll, Reply.got] using ih
    | error | noChange =>
      simp [program, execute, Test.eval, bad, expected, poll, Reply.got, accepted, neg, zero]
    | status pid code =>
      by_cases same : (pid : Int) = child <;> cases code <;>
        simp [program, execute, Test.eval, bad, expected, poll, Reply.got, accepted, same]

/-- Termination needs a non-interrupted wait reply. Under this assumption
    the helper consumes exactly the interruption prefix and that one reply. -/
theorem terminates (child : Int) (pos : 0 < child) (n : Nat) (r : Reply) (rest : List Reply)
    (final : r ≠ .interrupted) :
    execute child program none (List.replicate n .interrupted ++ r::rest) =
      .done (accepted child r) rest := by
  rw [trace]
  induction n with
  | zero => simp [expected, Int.not_le.mpr pos, final]
  | succ n ih =>
    simpa [expected, Int.not_le.mpr pos, List.replicate_succ] using ih

structure Certified (source : String) : Prop where
  profile : source = render program
  behavior : ∀ child xs, execute child program none xs = expected child xs
  termination : ∀ child, 0 < child → ∀ n r rest, r ≠ .interrupted →
    execute child program none (List.replicate n .interrupted ++ r::rest) =
      .done (accepted child r) rest

end Process

set_option maxRecDepth 8192 in
theorem process : Process.Certified processSource :=
  ⟨rfl, Process.trace, Process.terminates⟩

structure Verified : Prop where
  input : Allocation
  destinations : Paths
  linker : Arguments
  stages : Bootstrap
  wait : Process.Certified processSource

theorem verified : Verified := ⟨allocation, paths, arguments, bootstrap, process⟩

end CLean.Driver
