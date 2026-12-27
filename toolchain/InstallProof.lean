/- The project supplies installSource from the exact install.h snapshot. -/
namespace CLean.Install

inductive Step where
  | stage | select | handoff

def script := [Step.stage,.select,.handoff]

def statement : Step → String
  | .stage => "    if (rename(second,target)) reject(\"cannot stage bootstrap release\");\n"
  | .select =>
    "    if (rename(link,\"build/current\")) {\n" ++
    "        if (rename(target,second)) fprintf(stderr,\"clean: retained unselected %s\\n\",target);\n" ++
    "        reject(\"cannot select bootstrap release\");\n" ++
    "    }\n"
  | .handoff => "    alias(\"build/clean\",\"current/clean\");\n"

def render (steps : List Step) :=
  "#ifndef CLEAN_INSTALL_H\n#define CLEAN_INSTALL_H\n\n" ++
  "static void install(const char *second,const char *target,const char *link) {\n" ++
  String.join (steps.map statement) ++ "}\n#endif\n"

set_option maxRecDepth 4096 in
theorem profile : installSource = render script := by rfl

/-- POSIX outcomes. A failed rename leaves its destination unchanged.
    The alias helper is idempotent on an already installed link. -/
structure Ops where
  stage : Bool
  select : Bool
  restore : Bool
  handoff : Bool

/-- Generation numbers identify whole immutable directories. The new
    directory is either private under second or public under target.
    Only the private copy is subject to atexit cleanup. -/
structure State where
  staged : Bool
  current : Option Nat
  linked : Bool
  deriving DecidableEq

def initial (old : Option Nat) (linked : Bool) : State := ⟨false,old,linked⟩

/-- One step also models the cleanup rename on failed selection. That
    rename affects only the unselected directory. -/
def step (ops : Ops) (fresh : Nat) (s : State) : Step → Bool × State
  | .stage => (ops.stage, {s with staged := ops.stage})
  | .select =>
    if ops.select then (true,{s with current := some fresh})
    else (false,{s with staged := !ops.restore})
  | .handoff =>
    if s.linked || ops.handoff then (true,{s with linked := true})
    else (false,s)

def execute (ops : Ops) (fresh : Nat) : List Step → State → Bool × State
  | [],s => (true,s)
  | op::rest,s =>
    let r := step ops fresh s op
    if r.1 then execute ops fresh rest r.2 else r

def run (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool) :=
  execute ops fresh script (initial old linked)

/-- The final handoff cannot fail when build/clean already tracks current. -/
theorem success (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool) :
    (run ops fresh old linked).1 = true ↔
      ops.stage = true ∧ ops.select = true ∧ (linked = true ∨ ops.handoff = true) := by
  simp [run,script,initial,execute,step]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- A successful operation leaves the complete generation reachable
    through both public links. -/
theorem published (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool)
    (ok : (run ops fresh old linked).1 = true) :
    (run ops fresh old linked).2 = ⟨true,some fresh,true⟩ := by
  obtain ⟨stage,select,alias⟩ := (success ops fresh old linked).mp ok
  simp [run,script,initial,execute,step,stage,select,alias]

/-- A complete immutable generation contains an executable and a sibling
    checker directory built together, both labeled by its identity. -/
structure Bundle where
  executable : Nat
  checker : Nat

def directory (persisted : Nat → Option Bundle) (fresh : Nat) (s : State) (g : Nat) :=
  if s.staged && g == fresh then some (Bundle.mk fresh fresh) else persisted g

/-- The preinstalled seed (or absence of build/clean) is not a published
    generation. An installed executable follows one snapshot of current.
    Its checker path resolves from the real executable, not a second
    independent lookup of current. -/
def resolve (s : State) := if s.linked then s.current else none

def Stable (s : State) (old : Option Nat) (fresh : Nat) (linked : Bool) : Prop :=
  (s.current = old ∧ s.linked = linked) ∨
  (s.current = some fresh ∧ s.staged = true ∧ (linked = true → s.linked = true))

private theorem prefixes (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool)
    (n : Nat) :
    Stable (execute ops fresh (script.take n) (initial old linked)).2 old fresh linked := by
  match n with
  | 0 => exact Or.inl ⟨rfl,rfl⟩
  | 1 => simp [Stable,script,initial,execute,step]; split <;> simp
  | 2 | _+3 =>
    simp [Stable,script,initial,execute,step]
    repeat' first | split <;> simp_all

/-- All prefixes, including any failing prefix, preserve the currently
    selected generation or move to a completely staged new generation.
    An in-flight executable can always use its original siblings. -/
theorem visibility (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool)
    (persisted : Nat → Option Bundle) (unused : persisted fresh = none)
    (previous : ∀ g, old = some g → persisted g = some ⟨g,g⟩)
    (n : Nat) :
    let s := (execute ops fresh (script.take n) (initial old linked)).2
    Stable s old fresh linked ∧
      (∀ g, old = some g → directory persisted fresh s g = some ⟨g,g⟩) ∧
      (∀ g, s.current = some g → directory persisted fresh s g = some ⟨g,g⟩) ∧
      (∀ g, resolve s = some g → (old = some g ∨ g = fresh) ∧
        directory persisted fresh s g = some ⟨g,g⟩) := by
  let s := (execute ops fresh (script.take n) (initial old linked)).2
  have safe : Stable s old fresh linked := prefixes ops fresh old linked n
  have past : ∀ g, old = some g → directory persisted fresh s g = some ⟨g,g⟩ := by
    intro g was
    have present := previous g was
    have ne : g ≠ fresh := by
      intro same
      rw [same,unused] at present
      contradiction
    simp [directory,ne,present]
  have live : ∀ g, s.current = some g → (old = some g ∨ g = fresh) ∧
      directory persisted fresh s g = some ⟨g,g⟩ := by
    intro g now
    rcases safe with ⟨same,_⟩ | ⟨selected,staged,_⟩
    · have was := same.symm.trans now
      exact ⟨Or.inl was,past g was⟩
    · have eq := Option.some.inj (now.symm.trans selected)
      exact ⟨Or.inr eq,by simp [directory,eq,staged]⟩
  refine ⟨safe,past,fun g h => (live g h).2,?_⟩
  intro g h
  change resolve s = some g at h
  unfold resolve at h
  split at h
  · exact live g h
  · contradiction

/-- On failed selection, rollback returns the new directory to private
    storage or retains it at its unselected name if rollback itself fails.
    After successful selection, even a first-time alias failure cannot
    put the selected generation under the private cleanup path. -/
theorem retention (ops : Ops) (fresh : Nat) (old : Option Nat) (linked : Bool)
    (fail : (run ops fresh old linked).1 = false) :
    let s := (run ops fresh old linked).2
    s.linked = linked ∧
      (if ops.stage && ops.select then
        s.current = some fresh ∧ s.staged = true ∧ linked = false
       else
        s.current = old ∧ s.staged = (ops.stage && !ops.restore)) := by
  simp [run,script,initial,execute,step] at fail ⊢
  repeat' first | split at fail <;> simp_all | split <;> simp_all

end CLean.Install
