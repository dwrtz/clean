import LoopSource

/-!
System V byte-copy profile. The decoder admits a TEST/JE entry, zero
extension of EDX, zeroing EAX, optional alignment, then one exact basic
block with an indexed byte load and store, ADD, CMP, JNE and a final RET.
All memory operands use RAX as a byte offset into the two borrowed spans.
-/
namespace CLean.MachineCopy
open Loop

/-- Decode the three basic blocks, checking both relative branch targets.
    The returned number is the nonnegative sign-extended ADD immediate. -/
def decode (bytes : List Nat) : Option Nat := do
  guard (bytes.all (· < 256))
  let 0x85 :: 0xd2 :: 0x74 :: skip :: 0x89 :: 0xd2 :: 0x31 :: 0xc0 :: tail := bytes
    | none
  guard (skip = 4 + (tail.length - 1) ∧ skip < 128)
  let body := match tail with
    | 0x0f :: 0x1f :: 0x84 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest => rest
    | _ => tail
  let [0x0f,0xb6,0x0c,0x06, 0x88,0x0c,0x07, 0x48,0x83,0xc0,inc,
       0x48,0x39,0xd0, 0x75,back, 0xc3] := body | none
  guard (inc < 128 ∧ back + body.length - 1 = 256)
  return inc

abbrev Memory := Heap UInt8

def write (h : Memory) (i : Nat) : Memory :=
  fun b j => if 0 = b ∧ i = j then h 1 i else h b j

/-- The single-loop block reads a byte through RSI, writes CL through
    RDI, and then tests the incremented 64-bit RAX against RDX.
    Running out of fuel or exceeding either span rejects execution. -/
def block (extent inc rdx : Nat) : Nat → Nat → Memory → Option Memory
  | 0, _, _ => none
  | fuel+1, rax, h =>
      if rax < extent then
        let next := (rax + inc) % 2^64
        let out := write h rax
        if next = rdx then some out else block extent inc rdx fuel next out
      else none

def execute (bytes : List Nat) (rdx : UInt64) (h : Memory) : Option Memory := do
  let inc ← decode bytes
  let n := rdx.toUInt32.toNat
  if n = 0 then return h
  block n inc n n 0 h

def copy : Copy := ⟨⟨0,.fixed 1,0⟩,some ⟨1,.fixed 1,0⟩⟩

theorem step {k : Kernel} (body : k.body = [copy]) (h : Memory) {i : Nat}
    (bound : i < 2^32) : write (run 0 k i 1 h) i = run 0 k (i+1) 1 h := by
  rw [run, body]
  funext b j
  simp [exec,copy,Copy.write,Copy.read,write,Access.raw,Factor.value,
    UInt32.toNat_ofNat',Nat.mod_eq_of_lt bound]

theorem loop {k : Kernel} (body : k.body = [copy]) (h : Memory) {n : Nat}
    (bound : n < 2^32) {fuel i : Nat} (rem : i + fuel = n) (positive : 0 < fuel) :
    block n 1 n fuel i (run 0 k i 1 h) = some (run 0 k n 1 h) := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ fuel ih =>
    rw [block, if_pos (show i < n by omega)]
    dsimp only
    rw [Nat.mod_eq_of_lt (show i+1 < 2^64 by omega), step body h (by omega)]
    split
    · next eq => rw [eq]
    · apply ih <;> omega

def signature (f : Loops.Function) : Bool :=
  decide (f.ty = .byte ∧ f.strideName = "" ∧
    f.kernel.spans = [⟨.fixed 1,1,true⟩,⟨.fixed 1,1,false⟩])

def Equivalent (k : Kernel) (bytes : List Nat) : Prop :=
  ∀ (rdx : UInt64) (h : Memory), rdx.toUInt32.toNat ≤ k.limit →
    execute bytes rdx h = some (run 0 k rdx.toUInt32.toNat 1 h)

theorem equivalent {k : Kernel} {bytes : List Nat} (body : k.body = [copy])
    (code : decode bytes = some 1) : Equivalent k bytes := by
  intro rdx h _
  unfold execute
  rw [code]
  change (if rdx.toUInt32.toNat = 0 then some h else
    block rdx.toUInt32.toNat 1 rdx.toUInt32.toNat rdx.toUInt32.toNat 0 h) = _
  split
  · next zero => rw [zero]; rfl
  · exact loop body h (UInt32.toNat_lt _) (Nat.zero_add _) (by omega)

structure Certified (src emitted : String) (fs : List Loops.Function)
    (name symbol : String) (bytes : List Nat) : Prop where
  source : Loops.Certified src emitted fs
  entry : ∃ f, fs.head? = some f ∧ f.name = name ∧ symbol = name ∧
    signature f = true ∧ Equivalent f.kernel bytes

end CLean.MachineCopy
