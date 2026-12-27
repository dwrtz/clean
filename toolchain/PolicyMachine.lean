import Policy

/-!
System V x86-64 profile of the outlined policy checker. RDI points to the
live state. Offsets 0, 8, 16, 24 hold cursor, ok, codes and used. The two
64-bit-cell arrays are disjoint from each other and the struct. All live
addresses are representable, pointer arithmetic does not wrap, the caller
provides a valid return stack and no other writer interferes. Proc.State
represents these disjoint regions, with ghost sizes for the two arrays.
No input register or condition-code value other than RDI is assumed.
-/
namespace CLean.PolicyMachine
open Proc
set_option maxRecDepth 8192

structure Immediates where
  initial : UInt64
  empty : UInt64
  mark : UInt64
  decrement : UInt64
  upper : UInt64
  failure : UInt64

def canonical : Immediates := ⟨1,0,1,1,2,0⟩

private def rel8 (next disp dest : Nat) : Bool :=
  if disp < 128 then next + disp == dest else next + disp == dest + 256

/-- Decode the four blocks and the sole alignment NOP. Check exact register
    numbers, byte offsets and all six signed branch destinations. Only
    nonnegative immediates with zero high bytes are admitted. -/
def decode (bytes : List Nat) : Option Immediates := do
  guard (bytes.all (· < 256))
  let [0x48,0x8b,7, 0x48,0xc7,0x47,8,initial,0,0,0, 0x48,0x85,0xc0, 0x74,stop,
       0x48,0x8b,0x4f,16, 0xeb,start, 0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] :=
    bytes.take 32 | none
  guard (rel8 16 stop 91 && rel8 22 start 61)
  let [0x48,0x8b,0x77,24, 0x48,0x8d,0x14,0xd6, 0x48,0x83,0x3a,empty, 0x75,reject,
       0x48,0xc7,2,mark,0,0,0, 0x48,0x8b,7, 0x48,0x85,0xc0, 0x74,done] :=
    (bytes.drop 32).take 29 | none
  guard (rel8 46 reject 78 && rel8 61 done 91)
  let [0x48,0x83,0xe8,dec, 0x48,0x89,7, 0x48,0x8b,0x14,0xc1, 0x48,0x83,0xfa,upper,
       0x76,inRange] := (bytes.drop 61).take 17 | none
  guard (rel8 78 inRange 32)
  let [0x48,0xc7,0x47,8,failure,0,0,0, 0x48,0x85,0xc0, 0x75,again, 0xc3] :=
    bytes.drop 78 | none
  guard (rel8 91 again 61)
  guard (empty < 128 ∧ dec < 128 ∧ upper < 128)
  return ⟨UInt64.ofNat initial,UInt64.ofNat empty,UInt64.ofNat mark,
          UInt64.ofNat dec,UInt64.ofNat upper,UInt64.ofNat failure⟩

/-- PC 61 subtracts from RAX and stores it to cursor, then loads
    RCX[RAX] into RDX. The unsigned CMP sets CF for borrow and ZF for
    equality. JBE tests CF or ZF. The taken path computes RSI + 8*RDX.
    The failure path at PC 78 preserves RAX. Success reloads cursor. -/
def advance (m : Immediates) (s : State) (rax : UInt64) : Option (State × UInt64) := do
  let index := rax - m.decrement
  let u := s.set "cursor" index
  guard (index.toNat < u.size "codes")
  let rdx := u.cell "codes" index.toNat
  if rdx < m.upper ∨ rdx = m.upper then
    guard (rdx.toNat < u.size "used")
    if u.cell "used" rdx.toNat = m.empty then
      let t := u.write "used" rdx.toNat m.mark
      return (t,t.word "cursor")
  return (u.set "ok" m.failure,index)

/-- All three TEST RAX,RAX instructions check whether to return. The
    first uses the value loaded at entry. The others use the value left
    by the preceding path through the loop. -/
def loop (m : Immediates) : Nat → State → UInt64 → Option State
  | 0, s, rax => if rax = 0 then some s else none
  | fuel+1, s, rax =>
      if rax = 0 then some s else do
        let (t,next) ← advance m s rax
        loop m fuel t next

def execute (bytes : List Nat) (s : State) : Option State := do
  let m ← decode bytes
  let rax := s.word "cursor"
  loop m rax.toNat (s.set "ok" m.initial) rax

private def pred (s : State) := s.set "cursor" (s.word "cursor" - 1)

private theorem body (s : State) (hi : Policy.count (pred s) < s.size "codes")
    (hu : 3 ≤ s.size "used") :
    advance canonical s (s.word "cursor") =
      some (Policy.step (pred s),(Policy.step (pred s)).word "cursor") := by
  let u := pred s
  let i := Policy.count u
  let id := Policy.code u i
  have jb : u.cell "codes" i < 2 ∨ u.cell "codes" i = 2 ↔ id < 3 := by
    rw [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
    change id < 2 ∨ id = 2 ↔ _
    omega
  have access : i < u.size "codes" := hi
  unfold advance
  change (do
    guard (i < u.size "codes")
    let rdx := u.cell "codes" i
    if rdx < 2 ∨ rdx = 2 then
      guard (id < u.size "used")
      if u.cell "used" id = 0 then
        let t := u.write "used" id 1
        return (t,t.word "cursor")
    return (u.set "ok" 0,u.word "cursor")) = some (Policy.step u,(Policy.step u).word "cursor")
  by_cases valid : id < 3
  · have bound : id < u.size "used" := Nat.lt_of_lt_of_le valid hu
    by_cases free : u.cell "used" id = 0
    · simp [access, jb, valid, bound, free, Policy.step, i, id] <;> rfl
    · simp [access, jb, valid, bound, free, Policy.step, i, id] <;> rfl
  · simp [access, jb, valid, Policy.step, i, id] <;> rfl

private def condition : Guard := ⟨.ne,.field "cursor",.lit 0⟩
private def iteration : Stmt :=
  .seq (.assign "cursor" (.bin .sub (.field "cursor") (.lit 1)))
       (.seq (.call "cl_check_code") .skip)

private theorem next (s : State) (ready : Policy.Ready s) :
    Policy.count (Policy.step s) = Policy.count s ∧ Policy.Ready (Policy.step s) := by
  unfold Policy.step
  dsimp only
  split <;> exact ⟨rfl,ready⟩

private theorem run (n : Nat) (s : State) (ready : Policy.Ready s) (len : Policy.count s = n) :
    ∃ t, loop canonical n s (s.word "cursor") = some t ∧
      Runs Policy.Translation.program (.loop condition iteration) s t := by
  induction n generalizing s with
  | zero =>
    have zero : s.word "cursor" = 0 := UInt64.toNat_inj.mp len
    refine ⟨s,by rw [loop, if_pos zero],.stop ?_⟩
    change some (s.word "cursor" != (0 : UInt64)) = some false
    simp [zero]
  | succ n ih =>
    have nz : s.word "cursor" ≠ 0 := by
      intro eq
      exact Nat.succ_ne_zero n (len.symm.trans (UInt64.toNat_inj.mpr eq))
    have test : condition.eval s = some true := by
      change some (s.word "cursor" != (0 : UInt64)) = some true
      simp [nz]
    have len' : Policy.count (pred s) = n := by
      change (s.word "cursor" - 1).toNat = n
      unfold Policy.count at len
      rw [UInt64.toNat_sub_of_le _ _
        (by rw [UInt64.le_iff_toNat_le,len]; exact Nat.succ_le_succ (Nat.zero_le n))]
      rw [len,UInt64.toNat_one,Nat.add_sub_cancel]
    have bound : Policy.count (pred s) < s.size "codes" :=
      by rw [len']; exact Nat.le_trans (Nat.le_of_eq len.symm) ready.1
    have tick := Policy.cl_check_code_spec.call (name := "cl_check_code") (by rfl)
    obtain ⟨_,call,rfl⟩ := tick (pred s) ⟨bound,ready.2⟩
    obtain ⟨same,preserved⟩ := next (pred s) ⟨Nat.le_of_lt bound,ready.2⟩
    obtain ⟨t,done,trace⟩ := ih _ preserved (same.trans len')
    refine ⟨t,?_,.step test (.seq (.assign rfl) (.seq call .skip)) trace⟩
    rw [loop, if_neg nz, body s bound ready.2]
    exact done

def Certified (bytes : List Nat) : Prop :=
  ∀ s, Policy.Ready s → ∃ t, execute bytes s = some t ∧
    Runs Policy.Translation.program Policy.cl_policy s t ∧ Policy.Frame s t ∧
    Policy.count t = 0 ∧ (t.word "ok" = 1 ↔ Policy.Allowed s (Policy.count s))

/-- The same final state is reached by the machine blocks and by the
    checked policy procedure. Transfer the complete functional and frame
    contract using determinism of the procedure semantics. -/
theorem correct (bytes : List Nat) (ok : decode bytes = some canonical) :
    Certified bytes := by
  intro s ready
  obtain ⟨t,machine,trace⟩ := run (Policy.count s) (s.set "ok" 1) ready rfl
  have exactRun : Runs Policy.Translation.program Policy.cl_policy s t :=
    .seq (.assign rfl) (.seq trace .skip)
  obtain ⟨u,other,contract⟩ := Policy.cl_policy_spec s ready
  have eq := exactRun.deterministic other
  subst u
  refine ⟨t,?_,exactRun,contract⟩
  unfold execute
  rw [ok]
  exact machine

end CLean.PolicyMachine
