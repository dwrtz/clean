import Rounding

/-!
A checked 4-element specialization of a vector kernel. RDI and RSI are
distinct 4-float windows. XMM0 lane zero carries the scalar argument.
All other XMM contents are arbitrary. Every accepted sequence performs
exactly one unaligned packed store to RSI immediately before returning.
-/
namespace CLean.SIMD
open Loop

abbrev Pack (α : Type) := Fin 4 → α
abbrev Regs (α : Type) := Nat → Pack α

variable {α : Type}

def set (r : Regs α) (dst : Nat) (v : Pack α) : Regs α :=
  fun i => if i = dst then v else r i

def shuffle (a b : Pack α) (imm : Nat) : Pack α :=
  fun i =>
    let selector : Fin 4 := ⟨(imm / 4 ^ i.val) % 4, Nat.mod_lt _ (by decide)⟩
    if i.val < 2 then a selector else b selector

def packed (ops : Vector.Ops α) (a b : Pack α) (opcode : Nat) : Option (Pack α) :=
  match opcode with
  | 0x58 => some fun i => ops.add (a i) (b i)
  | 0x59 => some fun i => ops.mul (a i) (b i)
  | 0x5c => some fun i => ops.sub (a i) (b i)
  | _ => none

/-- Legacy SSE without prefixes. Register operands use ModR/M mod=11,
    memory operands mod=00 with exactly [RDI] or [RSI]. -/
def walk (ops : Vector.Ops α) (h : Heap α) : Regs α → List Nat → Option (Pack α)
  | r, 0x0f :: 0x11 :: m :: [0xc3] => do
    guard (m < 64 ∧ m % 8 = 6)
    return r (m / 8)
  | r, 0x0f :: 0x10 :: m :: rest => do
    guard (m < 64 ∧ (m % 8 = 6 ∨ m % 8 = 7))
    let buf := if m % 8 = 7 then 0 else 1
    walk ops h (set r (m / 8) (fun i => h buf i.val)) rest
  | r, 0x0f :: 0xc6 :: m :: imm :: rest => do
    guard (192 ≤ m)
    let dst := m / 8 % 8
    walk ops h (set r dst (shuffle (r dst) (r (m % 8)) imm)) rest
  | r, 0x0f :: op :: m :: rest => do
    guard (192 ≤ m)
    let dst := m / 8 % 8
    let v ← packed ops (r dst) (r (m % 8)) op
    walk ops h (set r dst v) rest
  | _, _ => none

def lanes (bytes : List Nat) (ops : Vector.Ops α) (a : α) (h : Heap α)
    (r : Regs α) : Option (Pack α) := do
  guard (bytes.all (· < 256))
  walk ops h (set r 0 (fun i => if i.val = 0 then a else r 0 i)) bytes

def store (h : Heap α) (v : Pack α) : Heap α :=
  fun b i => if ok : b = 1 ∧ i < 4 then v ⟨i,ok.2⟩ else h b i

def execute (bytes : List Nat) (ops : Vector.Ops α) (a : α) (h : Heap α)
    (r : Regs α) : Option (Heap α) :=
  (lanes bytes ops a h r).map (store h)

/-- The wrapper calls exactly the first function with two unit-stride
    4-element buffers, one float coefficient and count four. -/
def signature (f : Vectors.Function) : Bool :=
  let k := f.kernel
  decide (f.strideName = "" ∧ k.ty = .f32 ∧ k.arity = 1 ∧ k.limit ≥ 4 ∧
    k.spans = [⟨.fixed 1,1,false⟩,⟨.fixed 1,1,true⟩] ∧ k.dst = ⟨1,.fixed 1,0⟩)

def Equivalent (k : Vector.Kernel) (bytes : List Nat) : Prop :=
  ∀ {β : Type} (ops : Vector.Ops β),
    (∀ x y, ops.add x y = ops.add y x) → (∀ x y, ops.mul x y = ops.mul y x) →
    ∀ a h r, execute bytes ops a h r = some (Vector.run ops (fun _ => a) k 4 1 h)

theorem equivalent {k : Vector.Kernel} {bytes : List Nat}
    (checked : Vector.Correct k) (dst : k.dst = ⟨1,.fixed 1,0⟩)
    (input : Vector.Inputs k 4 1)
    (compute : ∀ {β : Type} (ops : Vector.Ops β),
      (∀ x y, ops.add x y = ops.add y x) → (∀ x y, ops.mul x y = ops.mul y x) →
      ∀ a h r, lanes bytes ops a h r =
        some (fun i => k.value ops (fun _ => a) h i.val 1)) :
    Equivalent k bytes := by
  intro β ops ha hm a h r
  rw [execute, compute ops ha hm]
  apply congrArg some
  funext b i
  unfold store
  split
  · next ok =>
    obtain ⟨rfl,hi⟩ := ok
    symm
    simpa [dst,Access.index,Factor.value] using checked.value ops (fun _ => a) h input hi
  · next no =>
    symm
    apply checked.frame ops (fun _ => a) h input
    simp only [dst,Access.index,Factor.value,Nat.mul_one,Nat.add_zero]
    intro j hj isb eq
    exact no ⟨isb.symm,eq ▸ hj⟩

structure Certified (src emitted : String) (fs : List Vectors.Function)
    (name symbol : String) (bytes : List Nat) : Prop where
  source : Vectors.Certified src emitted fs
  entry : ∃ f, fs.head? = some f ∧ f.name = name ∧ symbol = "cl_packed4" ∧
    signature f = true ∧ Equivalent f.kernel bytes

theorem Certified.equivalent {src emitted fs name symbol bytes}
    (proof : Certified src emitted fs name symbol bytes) {f : Vectors.Function}
    (first : fs.head? = some f) : Equivalent f.kernel bytes := by
  obtain ⟨g,head,_,_,_,eq⟩ := proof.entry
  cases Option.some.inj (head.symm.trans first)
  exact eq

theorem rounded {k : Vector.Kernel} {bytes : List Nat} (valid : Equivalent k bytes)
    (a : Option Int) (h : Heap (Option Int)) (r : Regs (Option Int)) :
    execute bytes Rounding.ops a h r =
      some (Vector.run Rounding.ops (fun _ => a) k 4 1 h) := by
  apply valid
  · intro x y
    cases x <;> cases y <;> simp [Rounding.ops,Rounding.add,Int.add_comm]
  · intro x y
    cases x <;> cases y <;> simp [Rounding.ops,Rounding.mul,Int.mul_comm]

macro "prove_simd " program:ident fn:ident proof:ident : tactic =>
  `(tactic| (
    apply CLean.SIMD.equivalent (k := $fn:term) $proof:term rfl ⟨by decide, by decide, by decide⟩
    intro β ops ha hm a h r
    apply congrArg some
    funext i
    have splitLane : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases splitLane with rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [set, shuffle, Vector.Kernel.value,
        Vector.Kernel.body, Vector.Expr.eval, Vector.Op.apply, Access.index,
        Factor.value, $fn:term, $program:term, ha, hm]))

end CLean.SIMD
