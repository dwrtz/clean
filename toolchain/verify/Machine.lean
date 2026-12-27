import Validate

/-!
Small System V AMD64 leaf functions. The decoder consumes *all* of the
function bytes, including its one final RET. No memory operand, branch,
implicit input, call or callee-saved register is admitted. The observation
at return is the 64-bit value of RAX. See Machine.md for the trust boundary.
-/
namespace CLean.Machine

inductive Reg where
  | ax | dx | si | di
  deriving DecidableEq, Repr

private def reg : Nat → Option Reg
  | 0 => some .ax
  | 2 => some .dx
  | 6 => some .si
  | 7 => some .di
  | _ => none

inductive Instr where
  | mov (dst src : Reg)
  | add (dst src : Reg)
  | sub (dst src : Reg)
  | imul (dst src : Reg)
  | lea (dst base index : Reg) (scale : Nat)
  deriving DecidableEq, Repr

/-- Register-only ModR/M. The reg field and r/m field exchange roles
    according to the opcode's direction bit. -/
private def rr (mk : Reg → Reg → Instr) (forward : Bool) (modrm : UInt8) : Option Instr := do
  let m := modrm.toNat
  guard (m / 64 = 3)
  let r ← reg (m / 8 % 8)
  let rm ← reg (m % 8)
  return if forward then mk r rm else mk rm r

/-- Only the no-displacement SIB addressing form. The register subset
    excludes both special codes (index 4 and base 5). -/
private def address (modrm sib : UInt8) : Option Instr := do
  let m := modrm.toNat
  let s := sib.toNat
  guard (m / 64 = 0 ∧ m % 8 = 4)
  let dst ← reg (m / 8 % 8)
  let base ← reg (s % 8)
  let index ← reg (s / 8 % 8)
  return .lea dst base index (2 ^ (s / 64))

private def binary (op modrm : UInt8) : Option Instr :=
  match op.toNat with
  | 0x89 => rr .mov false modrm
  | 0x8b => rr .mov true modrm
  | 0x01 => rr .add false modrm
  | 0x03 => rr .add true modrm
  | 0x29 => rr .sub false modrm
  | 0x2b => rr .sub true modrm
  | _ => none

/-- REX.W on every arithmetic or register operation. Unrecognized bytes,
    truncated instructions and trailing bytes fail closed. -/
def decode : List UInt8 → Option (List Instr)
  | [0xc3] => some []
  | 0x48 :: 0x0f :: 0xaf :: m :: rest => do
    return (← rr .imul true m) :: (← decode rest)
  | 0x48 :: 0x8d :: m :: s :: rest => do
    return (← address m s) :: (← decode rest)
  | 0x48 :: op :: m :: rest => do
    return (← binary op m) :: (← decode rest)
  | _ => none

abbrev State := Reg → UInt64

private def write (s : State) (dst : Reg) (v : UInt64) : State :=
  fun r => if r = dst then v else s r

/-- Addition, subtraction and the low word of signed multiplication all
    operate modulo 2^64. LEA computes an address without dereferencing it. -/
def step (s : State) : Instr → State
  | .mov d r => write s d (s r)
  | .add d r => write s d (s d + s r)
  | .sub d r => write s d (s d - s r)
  | .imul d r => write s d (s d * s r)
  | .lea d b i scale =>
    write s d (s b + if scale = 1 then s i else s i * UInt64.ofNat scale)

def entry (ρ : Nat → UInt64) (rax : UInt64) : State
  | .ax => rax
  | .di => ρ 0
  | .si => ρ 1
  | .dx => ρ 2

def execute (bytes : List UInt8) (ρ : Nat → UInt64) (rax : UInt64) : Option UInt64 := do
  let code ← decode bytes
  return (code.foldl step (entry ρ rax)) .ax

/-- The result must hold even for an arbitrary initial RAX and arbitrary
    values in unused argument registers. The same source tree is linked
    to the original C, emitted C, emitted Lean and observed return value. -/
structure Certified (src tokens ast native defs : String) (fs : List Fn)
    (symbol : String) (bytes : List UInt8) : Prop where
  source : Accepted src tokens ast native defs fs
  result : ∃ f : Fn, fs = [f] ∧ f.name = symbol ∧ f.params.length ≤ 3 ∧
    ∀ (ρ : Nat → UInt64) (rax : UInt64), execute bytes ρ rax = some (f.body.eval ρ)

end CLean.Machine
