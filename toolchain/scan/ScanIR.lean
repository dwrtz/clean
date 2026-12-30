import Init

namespace CLean.Scan

abbrev Bytes := Nat → UInt8

inductive Op where
  | add | sub | mul | band | bor | xor | lo | hi
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Op.eval (a b : UInt8) : Op → UInt8
  | .add => a + b | .sub => a - b | .mul => a * b
  | .band => a &&& b | .bor => a ||| b | .xor => a ^^^ b
  | .lo => min a b | .hi => max a b
  | .eq => if a = b then 1 else 0 | .ne => if a ≠ b then 1 else 0
  | .lt => if a < b then 1 else 0 | .le => if a ≤ b then 1 else 0
  | .gt => if a > b then 1 else 0 | .ge => if a ≥ b then 1 else 0

/-- A byte stream. Delay has an initial value and the previous value of
    an arbitrary stream. Nested delays represent finite histories. -/
inductive Expr where
  | load (offset : Nat)
  | lit (value : UInt8)
  | bin (op : Op) (a b : Expr)
  | pick (mask yes no : Expr)
  | delay (initial : UInt8) (x : Expr)
  deriving DecidableEq, Repr

def eval (p : Bytes) (i : Nat) : Expr → UInt8
  | .load k => p (i+k)
  | .lit b => b
  | .bin op a b => op.eval (eval p i a) (eval p i b)
  | .pick c a b => if eval p i c = 0 then eval p i b else eval p i a
  | .delay d x => if i = 0 then d else eval p (i-1) x

inductive Mode | sum | minimum | maximum deriving DecidableEq, Repr
def Mode.join : Mode → Nat → Nat → Nat
  | .sum => fun x y => x + y | .minimum => min | .maximum => max
def Mode.unit : Mode → Nat
  | .minimum => 255 | _ => 0

structure Output where
  mode : Mode
  term : Expr
  deriving DecidableEq, Repr

structure Spec where
  reach : Nat
  outputs : List Output

/-- Independent reference visits every complete window from left to right. -/
def fold (m : Mode) (f : Nat → Nat) (i : Nat) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n+1 => fold m f (i+1) (m.join acc (f i)) n

def Output.value (p : Bytes) (n : Nat) (o : Output) :=
  fold o.mode (fun i => (eval p i o.term).toNat) 0 o.mode.unit n

def Spec.run (s : Spec) (p : Bytes) (n : Nat) :=
  s.outputs.map (Output.value p (n - s.reach))

/- An SSA block. References are zero based and must precede their use.
   All delay registers are local to a pass. -/
inductive Inst where
  | load (offset : Nat)
  | lit (value : UInt8)
  | bin (op : Op) (a b : Nat)
  | pick (mask yes no : Nat)
  | delay (initial : UInt8) (x : Nat)
  deriving Repr

structure Pass where
  vector : Bool
  code : List Inst
  sinks : List (Mode × Nat)
  guard : Option Nat := none
  deriving Repr

abbrev Program := List Pass

def Inst.valid (reach size : Nat) : Inst → Bool
  | .load k => k ≤ reach
  | .lit _ => true
  | .bin _ a b => a < size && b < size
  | .pick c a b => c < size && a < size && b < size
  | .delay _ x => x < size

def validCode (reach size : Nat) : List Inst → Bool
  | [] => true
  | x::xs => x.valid reach size && validCode reach (size+1) xs

def Inst.stateful : Inst → Bool
  | .delay .. => true
  | _ => false

def Pass.guardOK (b : Pass) : Bool :=
  match b.guard with
  | none => true
  | some g => g < b.code.length && !(b.code.drop (g+1)).any Inst.stateful &&
              b.sinks.all fun (m,_) => decide (m ≠ .minimum)

def valid (reach : Nat) (prog : Program) : Bool :=
  reach < 2^56 && !prog.isEmpty && prog.all fun pass =>
    validCode reach 0 pass.code && pass.guardOK && !pass.sinks.isEmpty &&
    pass.sinks.all fun (_, i) => i < pass.code.length

def node (env : List Expr) (i : Nat) := env[i]?.getD (.lit 0)

def Inst.expand (env : List Expr) : Inst → Expr
  | .load k => .load k
  | .lit v => .lit v
  | .bin op a b => .bin op (node env a) (node env b)
  | .pick c a b => .pick (node env c) (node env a) (node env b)
  | .delay v x => .delay v (node env x)

def expand (env : List Expr) : List Inst → List Expr
  | [] => env
  | inst :: rest => expand (env ++ [inst.expand env]) rest

def Pass.outputs (pass : Pass) : List Output :=
  let env := expand [] pass.code
  pass.sinks.map fun (m,i) => ⟨m, match pass.guard with
    | none => node env i
    | some g => .pick (node env g) (node env i) (.lit 0)⟩

def decode (prog : Program) := prog.flatMap Pass.outputs

/-- The physical loads issued by each block, including any dead registers,
    lie inside the exact readable span. -/
theorem loads (reach size : Nat) (xs : List Inst) (ok : validCode reach size xs)
    (k : Nat) (reads : Inst.load k ∈ xs) (base lane width n : Nat)
    (complete : base+width ≤ n-reach) (inBlock : lane < width) (limit : n < 2^56) :
    base+lane+k < n ∧ base+width < 2^64 := by
  induction xs generalizing size with
  | nil => contradiction
  | cons x xs ih =>
    simp only [validCode, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp reads with h | h
    · subst x
      have hk := ok.1
      simp [Inst.valid] at hk
      omega
    · exact ih (size+1) ok.2 h

theorem ssaSize (env : List Expr) (xs : List Inst) :
    (expand env xs).length = env.length + xs.length := by
  induction xs generalizing env with
  | nil => simp [expand]
  | cons x xs ih => rw [expand, ih]; simp; omega

end CLean.Scan
