namespace CM
open CL Project

abbrev Tables := Nat → Obj
def index (n : Nat) (op : Op) := op.key % n
def contents (n : Nat) (b : Tables) : View := fun k => view (b (k % n)) k
def set {α : Type} (b : Nat → α) (i : Nat) (x : α) := fun j => if j = i then x else b j

-- A call identifier is fresh for each invocation, even on a reused thread.
inductive Phase where
  | idle
  | waiting (op : Op)
  | locked (op : Op)
  | applied (op : Op) (reply : Reply)
  | ready (op : Op) (reply : Reply)
  | returned (op : Op) (reply : Reply)
  deriving DecidableEq

def Phase.holds (n i : Nat) : Phase → Prop
  | .locked op | .applied op _ => index n op = i
  | _ => False

def Phase.ok : Phase → Prop
  | .idle => True
  | .waiting op | .locked op | .applied op _ | .ready op _ | .returned op _ => op.valid

def Phase.inactive : Phase → Prop
  | .idle | .returned _ _ => True
  | _ => False

structure State where
  tables : Tables
  phase : Nat → Phase

def initial : State := ⟨fun _ => Obj.empty,fun _ => .idle⟩
def State.move (s : State) (a : Nat) (p : Phase) : State := {s with phase := set s.phase a p}
def State.quiet (s : State) := ∀ a, (s.phase a).inactive

def Free (n : Nat) (s : State) (i : Nat) : Prop :=
  ∀ a, ¬ Phase.holds n i (s.phase a)

-- Only invocations and responses are observable. Include a distinct hidden
-- linearization event, with its own call identifier, for each actual commit.
inductive Event where
  | invoke (a : Nat) (op : Op)
  | point (a : Nat) (op : Op) (r : Reply)
  | reply (a : Nat) (r : Reply)
  | silent
  deriving DecidableEq, Repr

def visible : Event → Option Event
  | .invoke a op => some (.invoke a op)
  | .reply a r => some (.reply a r)
  | _ => none

def pointOnly : Event → Option (Op × Reply)
  | .point _ op r => some (op,r)
  | _ => none

def localEvent (a : Nat) (e : Event) : Option Event :=
  match e with
  | .invoke b _ | .point b _ _ | .reply b _ => if a = b then some e else none
  | .silent => none

-- Independent reference definition. A witness adds hidden sequential operations
-- without changing the public trace. Per-ID lists pin each operation to its
-- own invocation/response interval, including the exact arguments and reply.
inductive Legal (a : Nat) : List Event → Prop where
  | absent : Legal a []
  | pending (op) : Legal a [.invoke a op]
  | decided (op r) : Legal a [.invoke a op,.point a op r]
  | finished (op r) : Legal a [.invoke a op,.point a op r,.reply a r]

inductive Serial : List (Op × Reply) → View → Prop where
  | empty : Serial [] (fun _ => none)
  | next {log m op r t} (prior : Serial log m) (action : Spec m op r t) :
      Serial (log ++ [(op,r)]) t

def Linearizable (observed : List Event) (answer : View) : Prop :=
  ∃ witness : List Event, witness.filterMap visible = observed ∧
    (∀ a, Legal a (witness.filterMap (localEvent a))) ∧
    Serial (witness.filterMap pointOnly) answer

def Phase.events (a : Nat) : Phase → List Event
  | .idle => []
  | .waiting op | .locked op => [.invoke a op]
  | .applied op r | .ready op r => [.invoke a op,.point a op r]
  | .returned op r => [.invoke a op,.point a op r,.reply a r]

-- Acquisition and release are distinct steps. A response may be delayed
-- past another operation on the same key after unlock.
inductive Step (n : Nat) : State → Event → State → Prop where
  | invoke {s : State} (a : Nat) (op : Op)
      (fresh : s.phase a = .idle) (valid : op.valid) :
      Step n s (.invoke a op) (s.move a (.waiting op))
  | acquire {s : State} (a : Nat) (op : Op)
      (wait : s.phase a = .waiting op) (free : Free n s (index n op)) :
      Step n s .silent (s.move a (.locked op))
  | applyOp {s : State} (a : Nat) (op : Op) (p : Permit) (r : Reply) (o : Obj)
      (lock : s.phase a = .locked op)
      (ran : Exec (s.tables (index n op)) op p r o) :
      Step n s (.point a op r)
        ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩
  | unlock {s : State} (a : Nat) (op : Op) (r : Reply)
      (done : s.phase a = .applied op r) :
      Step n s .silent (s.move a (.ready op r))
  | respond {s : State} (a : Nat) (op : Op) (r : Reply)
      (ready : s.phase a = .ready op r) :
      Step n s (.reply a r) (s.move a (.returned op r))

inductive History (n : Nat) : List Event → State → Prop where
  | start : History n [] initial
  | next {es s e t} (before : History n es s) (step : Step n s e t) :
      History n (es ++ [e]) t

structure Safe (n : Nat) (s : State) : Prop where
  good : ∀ i, Good (s.tables i)
  valid : ∀ a, (s.phase a).ok
  unique : ∀ i a b, Phase.holds n i (s.phase a) → Phase.holds n i (s.phase b) → a = b

end CM
