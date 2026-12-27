import Machine
import Visitor
import CScalar
import Lean

/-!
X86-64 scalar units. Decode exact instruction boundaries, then symbolically
execute every conditional path to RET. A symbolic word is a CLean expression.
No part of the machine decoder inspects the C translation or a symbol name.
-/
namespace CLean.X86
open Machine

inductive Cond where
  | b | ae | e | ne | be | a
  deriving Repr

inductive Operand where
  | reg (r : Reg)
  | imm (n : Nat)
  deriving Repr

inductive Action where
  | ret
  | clear (r : Reg)
  | cmp (r : Reg) (src : Operand)
  | jump (cc : Cond) (target : Nat)
  | set (cc : Cond) (r : Reg)
  | cmov (cc : Cond) (r src : Reg)
  | mov (r : Reg) (src : Operand)
  | lowByte (r src : Reg)
  | bin (op : Op) (r : Reg) (src : Operand)
  | adc (r : Reg) (imm : Nat)
  | lea (r base index : Reg) (scale : Nat)
  | offset (r base : Reg) (disp : Nat)
  | shift (r : Reg) (count : Nat)
  deriving Repr

structure Instr where
  pc : Nat
  nextPC : Nat
  action : Action
  deriving Repr

private def reg : Nat → Option Reg
  | 0 => some .ax
  | 2 => some .dx
  | 6 => some .si
  | 7 => some .di
  | _ => none

/-- ModR/M register pair, in order r/m and reg. -/
private def pair (m : Nat) : Option (Reg × Reg) := do
  guard (m / 64 = 3)
  return (← reg (m % 8), ← reg (m / 8 % 8))

private def cond : Nat → Option Cond
  | 2 => some .b
  | 3 => some .ae
  | 4 => some .e
  | 5 => some .ne
  | 6 => some .be
  | 7 => some .a
  | _ => none

private def extension (n width : Nat) :=
  if n < width / 2 then n else 2^64 - width + n

private def destination (next n width : Nat) : Option Nat :=
  if n < width / 2 then some (next + n)
  else if width ≤ next + n then some (next + n - width)
  else none

private def le (a b c d : Nat) := a + b*256 + c*65536 + d*16777216

private def arith (m n : Nat) : Option Action := do
  guard (m / 64 = 3)
  let r ← reg (m % 8)
  match m / 8 % 8 with
  | 0 => return .bin .add r (.imm n)
  | 2 => return .adc r n
  | 4 => return .bin .band r (.imm n)
  | 5 => return .bin .sub r (.imm n)
  | 7 => return .cmp r (.imm n)
  | _ => none

private def registers (op m : Nat) : Option Action := do
  let (dst,src) ← pair m
  match op with
  | 0x01 => return .bin .add dst (.reg src)
  | 0x03 => return .bin .add src (.reg dst)
  | 0x21 => return .bin .band dst (.reg src)
  | 0x29 => return .bin .sub dst (.reg src)
  | 0x2b => return .bin .sub src (.reg dst)
  | 0x39 => return .cmp dst (.reg src)
  | 0x3b => return .cmp src (.reg dst)
  | 0x85 => guard (dst = src); return .cmp dst (.imm 0)
  | 0x89 => return .mov dst (.reg src)
  | 0x8b => return .mov src (.reg dst)
  | _ => none

/-- Unsupported encodings are rejected. In particular byte registers
    without REX are restricted to AL and DL, never AH through BH. -/
private def instruction (pc : Nat) : List Nat → Option (Action × Nat × List Nat)
  | 0xc3 :: rest => some (.ret,1,rest)
  | 0x31 :: m :: rest => do
    let (dst,src) ← pair m
    guard (dst = src)
    return (.clear dst,2,rest)
  | 0x0f :: 0xb6 :: m :: rest => do
    let (src,dst) ← pair m
    guard (m % 8 < 4)
    return (.lowByte dst src,3,rest)
  | 0x0f :: op :: m :: rest => do
    if 0x92 ≤ op ∧ op ≤ 0x97 then
      guard (m / 8 = 24 ∧ m % 8 < 4)
      return (.set (← cond (op % 16)) (← reg (m % 8)),3,rest)
    guard (0x82 ≤ op ∧ op ≤ 0x87)
    let b :: c :: d :: tail := rest | none
    return (.jump (← cond (op % 16)) (← destination (pc+6) (le m b c d) (2^32)),6,tail)
  | 0x48 :: 0x0f :: op :: m :: rest => do
    let (src,dst) ← pair m
    if op = 0xaf then return (.bin .mul dst (.reg src),4,rest)
    guard (0x42 ≤ op ∧ op ≤ 0x47)
    return (.cmov (← cond (op % 16)) dst src,4,rest)
  | 0x48 :: 0x83 :: m :: n :: rest => do
    return (← arith m (extension n 256),4,rest)
  | 0x48 :: 0x81 :: m :: a :: b :: c :: d :: rest => do
    return (← arith m (extension (le a b c d) (2^32)),7,rest)
  | 0x48 :: 0xc1 :: m :: n :: rest => do
    guard (m / 8 = 28)
    return (.shift (← reg (m % 8)) (n % 64),4,rest)
  | 0x48 :: 0x8d :: m :: n :: rest => do
    let dst ← reg (m / 8 % 8)
    if m / 64 = 0 ∧ m % 8 = 4 then
      return (.lea dst (← reg (n % 8)) (← reg (n / 8 % 8)) (2 ^ (n / 64)),4,rest)
    let src ← reg (m % 8)
    if m / 64 = 1 then return (.offset dst src (extension n 256),4,rest)
    guard (m / 64 = 2)
    let b :: c :: d :: tail := rest | none
    return (.offset dst src (extension (le n b c d) (2^32)),7,tail)
  | 0x48 :: op :: m :: rest => do
    if 0xb8 ≤ op ∧ op ≤ 0xbf then
      let b :: c :: d :: e :: f :: g :: h :: tail := rest | none
      let n := le m b c d + 2^32 * le e f g h
      return (.mov (← reg (op % 8)) (.imm n),10,tail)
    return (← registers op m,3,rest)
  | op :: n :: rest => do
    if 0x72 ≤ op ∧ op ≤ 0x77 then
      return (.jump (← cond (op % 16)) (← destination (pc+2) n 256),2,rest)
    guard (0xb8 ≤ op ∧ op ≤ 0xbf)
    let b :: c :: d :: tail := rest | none
    return (.mov (← reg (op % 8)) (.imm (le n b c d)),5,tail)
  | _ => none

private def decode : Nat → Nat → List Nat → Option (List Instr)
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, pc, bytes => do
    let (action,width,rest) ← instruction pc bytes
    let tail ← decode fuel (pc+width) rest
    return ⟨pc,pc+width,action⟩ :: tail

/-- ρ 0–2 are the System V arguments. ρ 3 is the arbitrary initial RAX. -/
structure State where
  get : Reg → Expr
  flags : Option (Expr × Expr)

private def initial : State where
  get
    | .ax => .arg 3
    | .di => .arg 0
    | .si => .arg 1
    | .dx => .arg 2
  flags := none

private def State.put (s : State) (r : Reg) (e : Expr) : State :=
  {s with get := fun k => if k = r then e else s.get k}

private def State.read (s : State) : Operand → Expr
  | .reg r => s.get r
  | .imm n => .lit n

private def State.guard (s : State) (cc : Cond) : Option Expr := do
  let (a,b) ← s.flags
  let test := match cc with
    | .e => Op.eq | .ne => .ne | .b => .lt | .ae => .ge | .be => .le | .a => .gt
  return .bin test a b

private def step (s : State) : Action → Option State
  | .clear r => some {(s.put r (.lit 0)) with flags := some (.lit 0,.lit 0)}
  | .cmp r src => some {s with flags := some (s.get r,s.read src)}
  | .mov r src => some (s.put r (s.read src))
  | .lowByte dst src => some (s.put dst (.bin .band (s.get src) (.lit 255)))
  | .bin op r src =>
    some {(s.put r (.bin op (s.get r) (s.read src))) with flags := none}
  | .shift r n => some {(s.put r (.bin .mul (s.get r) (.lit (2^n)))) with flags := none}
  | .lea r base idx scale =>
    let i := if scale = 1 then s.get idx else Expr.bin .mul (s.get idx) (.lit scale)
    some (s.put r (.bin .add (s.get base) i))
  | .offset r base n => some (s.put r (.bin .add (s.get base) (.lit n)))
  | .adc r n => do
    let carry := Expr.ite (← s.guard .b) (.lit 1) (.lit 0)
    return {(s.put r (.bin .add (.bin .add (s.get r) (.lit n)) carry)) with flags := none}
  | .set cc r => do
    let low := Expr.ite (← s.guard cc) (.lit 1) (.lit 0)
    return s.put r (.bin .bor (.bin .band (s.get r) (.lit (2^64-256))) low)
  | .cmov cc r src => do
    return s.put r (.ite (← s.guard cc) (s.get src) (s.get r))
  | .ret | .jump .. => none

private def walk (code : List Instr) : Nat → Nat → State → Option Expr
  | 0, _, _ => none
  | fuel+1, pc, state => do
    let i ← code.find? (·.pc == pc)
    match i.action with
    | .ret => return state.get .ax
    | .jump cc target =>
      return .ite (← state.guard cc) (← walk code fuel target state)
        (← walk code fuel i.nextPC state)
    | action => walk code fuel i.nextPC (← step state action)

/-- Each reaching path must return within the instruction count. Invalid
    flag uses, missing successors and jumps into operands fail the check. -/
def expand (bytes : List Nat) : Option Expr := do
  guard (bytes.all (· < 256))
  let code ← decode bytes.length 0 bytes
  walk code code.length 0 initial

def execute (bytes : List Nat) (ρ : Nat → UInt64) : Option UInt64 :=
  (expand bytes).map (·.eval ρ)

structure Symbol where
  name : String
  bytes : List Nat

structure Agrees (f : Fn) (symbol : Symbol) : Prop where
  name : f.name = symbol.name
  arity : f.params.length ≤ 3
  returns : ∀ ρ : Nat → UInt64, execute symbol.bytes ρ = some (f.body.eval ρ)

inductive Covers : List Fn → List Symbol → Prop where
  | nil : Covers [] []
  | cons : Agrees f sym → Covers fs syms → Covers (f::fs) (sym::syms)

structure Certified (src tokens ast native defs proposal : String) (fs : List Fn)
    (symbols : List Symbol) (text : List Nat) : Prop where
  source : Visitor.Complete src tokens ast native defs proposal fs
  coverage : symbols.flatMap Symbol.bytes = text
  result : Covers fs symbols

private theorem Covers.lookup {fs syms f} (table : Covers fs syms) (member : f ∈ fs) :
    ∃ sym ∈ syms, Agrees f sym := by
  induction table with
  | nil => cases member
  | cons here _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨_,List.mem_cons_self,here⟩
    · obtain ⟨sym,hs,ok⟩ := ih h
      exact ⟨sym,List.mem_cons_of_mem _ hs,ok⟩

/-- Compare every register result to the typed C17 call. The accompanying
    program proof covers all subexpressions, including unselected arms. -/
theorem Certified.c17 {src tokens ast native defs proposal fs symbols text}
    (h : Certified src tokens ast native defs proposal fs symbols text) (abi : CScalar.Rank) :
    CScalar.Program abi fs native ∧
    ∀ f ∈ fs, ∃ sym ∈ symbols, f.name = sym.name ∧
      ∀ ρ, (execute sym.bytes ρ).map (fun w => CScalar.convert abi w.toNat) =
        CScalar.call abi f ρ := by
  have c := CScalar.accepted abi h.source.accepted
  refine ⟨c,?_⟩
  intro f hf
  obtain ⟨sym,hs,ok⟩ := h.result.lookup hf
  refine ⟨sym,hs,ok.name,?_⟩
  intro ρ
  rw [ok.returns, c.returns f hf, Option.map_some, CScalar.lossless]

/- Perform a definitional reduction of the concrete instruction stream.
    The kernel checks both the reduction and the resulting equation. -/
open Lean Meta Elab Tactic in
elab "decode_x86" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,lhs,rhs) := (← g.getType).eq? | throwError "expected equality"
  unless lhs.isAppOf ``execute do throwError "expected an x86 execution"
  let args := lhs.getAppArgs
  let decoded ← reduce (← mkAppM ``expand #[args[0]!])
  unless decoded.isAppOf ``Option.some do throwError "unsupported x86 path or instruction"
  let val ← mkAppM ``CLean.Expr.eval #[args[1]!,decoded.appArg!]
  let eq ← mkEq (← mkAppM ``Option.some #[val]) rhs
  replaceMainGoal [← g.replaceTargetDefEq eq]

/-- Normalization for a pair of equality tests folded into one comparison
    after clearing bit one. The replacement holds for every 64-bit word. -/
theorem masked (x y : UInt64) (evenBit : y &&& 18446744073709551613 = y) :
    x &&& 18446744073709551613 = y ↔ x = y ∨ x = y + 2 := by
  have zero : y &&& 2 = 0 := by
    rw [← evenBit, UInt64.and_assoc, show (18446744073709551613 : UInt64) &&& 2 = 0 from rfl, UInt64.and_zero]
  have plus : y + 2 = y ||| 2 := by
    rw [← UInt64.toBitVec_inj, UInt64.toBitVec_add, UInt64.toBitVec_or]
    apply BitVec.add_eq_or_of_and_eq_zero
    rw [← UInt64.toBitVec_and,zero]; rfl
  rw [plus]
  constructor
  · intro h
    have split : x = (x &&& 18446744073709551613) ||| (x &&& 2) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, ← Nat.and_or_distrib_left]
      change x.toNat = (x &&& (-1)).toNat
      simp
    have eq : x &&& 2 = 0 ∨ x &&& 2 = 2 := by
      have h₂ : x &&& 2 ≤ 2 := UInt64.and_le_right
      have ne : x &&& 2 ≠ 1 := by
        intro he
        have id : x &&& 2 &&& 2 = x &&& 2 := by rw [UInt64.and_assoc,UInt64.and_self]
        rw [he] at id
        revert id
        decide
      rw [UInt64.le_iff_toNat_le] at h₂
      rw [ne_eq, ← UInt64.toNat_inj] at ne
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
      simp only [UInt64.toNat_ofNat] at *
      omega
    rw [h] at split
    rcases eq with a | a
    · rw [a, UInt64.or_zero] at split; exact Or.inl split
    · rw [a] at split; exact Or.inr split
  · rintro (rfl|rfl)
    · exact evenBit
    · rw [UInt64.and_comm]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and,UInt64.toNat_or,Nat.and_or_distrib_left,
        ← UInt64.toNat_and,UInt64.and_comm,evenBit]
      change y.toNat ||| 0 = y.toNat
      simp

/-- Decoding and the source evaluation are independent. All generated
    equalities must be discharged for arbitrary symbolic register values. -/
macro "prove_x86 " fn:ident : tactic =>
  `(tactic| (
    decode_x86
    simp (config := { decide := true }) [CLean.Expr.eval, CLean.Op.calc, CLean.Op.pick, $fn:term, masked] <;>
      first
      | grind (splits := 24)
      | (repeat' split
         all_goals
           first
           | rfl
           | decide
           | (simp only [ne_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
                UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat,
                UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul] at *
              omega))))

end CLean.X86
