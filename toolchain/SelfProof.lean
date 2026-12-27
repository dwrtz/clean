import Scalar
import Bytes
import Policy
import Borrow

/-!
The required interface lives apart from the implementation and its proofs.
A named theorem that only refers to the definition cannot discharge these
obligations. Run this consumer in a fresh Lean process after all three units.
-/
namespace CLean.Self
open Scalar

structure Decisions : Prop where
  space : ∀ c, cl_space c ≠ 0 ↔ c = 32 ∨ 9 ≤ c ∧ c ≤ 13
  digit : ∀ c, cl_digit c ≠ 0 ↔ 48 ≤ c ∧ c ≤ 57
  letter : ∀ c, cl_letter c ≠ 0 ↔ c = 95 ∨ 97 ≤ c ∧ c ≤ 122
  fits : ∀ n d : UInt64, d.toNat < 10 → (cl_fits n d ≠ 0 ↔ 10*n.toNat + d.toNat < 2^64)
  push : ∀ n d : UInt64, d.toNat < 10 → cl_fits n d ≠ 0 → (cl_push n d).toNat = 10*n.toNat + d.toNat
  op : ∀ c d, cl_op c d = (if d ≠ 61 then c else
      if c = 33 ∨ c = 60 ∨ c = 61 ∨ c = 62 then c + 256 else 0) ∧
    (c.toNat < 256 → (cl_op c d).toNat < 512 ∧ (cl_op c d).toUInt16.toUInt64 = cl_op c d)
  prec : ∀ x, cl_prec x =
      (if x = 42 then 7 else if x = 43 ∨ x = 45 then 6
       else if x = 60 ∨ x = 62 ∨ x = 316 ∨ x = 318 then 5
       else if x = 289 ∨ x = 317 then 4 else if x = 38 then 3
       else if x = 94 then 2 else if x = 124 then 1 else 0)
  capacity : ∀ u n cap, cl_room u n cap ≠ 0 ↔ u.toNat + n.toNat ≤ cap.toNat
  fuel : ∀ k, (cl_fuel k).toNat = k.toNat - 1 ∧
    (k ≠ 0 → (cl_fuel k).toNat < k.toNat) ∧
    ∀ o size body pos, Progress.run o size body k.toNat .call pos =
      if k = 0 then none else Progress.run o size body (cl_fuel k).toNat body pos
  bind : ∀ (o : Op) floor, cl_bind 0 floor = 0 ∧ cl_bind (cl_prec (.ofNat o.code)) floor =
      if floor ≤ UInt64.ofNat o.level then UInt64.ofNat (o.level + 1) else 0
  test : ∀ o : Op, cl_test (cl_prec (.ofNat o.code)) = if o.test then 1 else 0
  spelling : ∀ (o : Op) (t : Target),
    let n := cl_spelling (.ofNat o.code) (if t = .c then 0 else 1)
    0 < n ∧ n < 2^24 ∧ octets n = (o.symbol t).toList.flatMap String.utf8EncodeChar

theorem decisions : Decisions :=
  ⟨cl_space_spec,cl_digit_spec,cl_letter_spec,cl_fits_spec,cl_push_spec,cl_op_spec,
   cl_prec_spec,cl_room_spec,cl_fuel_spec,cl_bind_spec,cl_test_spec,cl_spelling_spec⟩

/-- The actual reservation and copy functions together preserve a
    terminating zero in a single 96-byte slot, leaving the suffix intact. -/
theorem reserve (heap : Loop.Heap UInt8) (n : Nat) (used : UInt64)
    (room : cl_room used 1 512 ≠ 0) (fits : n < 96) (nul : heap 1 n = 0) :
    let out := Loop.run 0 Bytes.cl_copy_name (n+1) 1 heap
    used.toNat < 512 ∧ (used+1).toNat = used.toNat+1 ∧
    out 0 n = 0 ∧ (∀ i ≤ n, out 0 i = heap 1 i) ∧
    (∀ b i, b ≠ 0 ∨ n < i → out b i = heap b i) := by
  obtain ⟨copy,frame⟩ := Bytes.cl_copy_name_spec heap (n := n+1) fits
  have bound : used.toNat + 1 ≤ 512 := (decisions.capacity used 1 512).mp room
  exact ⟨bound,by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change used.toNat + 1 < 2^64; omega)]; rfl,
    (copy n (by omega)).trans nul,fun i hi => copy i (by omega),frame⟩

def validReport (s : Proc.State) :=
  ∀ i, i < (s.word "cursor").toNat →
    (s.cell "codes" i).toNat < 3 ∧ ∀ j, i < j → j < (s.word "cursor").toNat →
      (s.cell "codes" i).toNat ≠ (s.cell "codes" j).toNat

/-- The precondition specifies the initialized tables supplied by the driver.
    Unknown or repeated ID values must reject, in any order. -/
theorem audit : Proc.Total Policy.Translation.program Policy.cl_policy
    (fun s => (s.word "cursor").toNat ≤ s.size "codes" ∧ 3 ≤ s.size "used" ∧
      ∀ i < 3, s.cell "used" i = 0)
    (fun s t => (t.word "ok" = 1 ↔ validReport s) ∧
      t.word "cursor" = 0 ∧ s.size = t.size ∧
      ∀ x j, x ≠ "used" ∨ j ≥ 3 → t.cell x j = s.cell x j) := by
  rintro s ⟨size,slots,zero⟩
  obtain ⟨t,run,frame,last,ok⟩ := Policy.cl_policy_spec s ⟨size,slots⟩
  refine ⟨t,run,ok.trans ?_,UInt64.toNat_inj.mp last,frame.1,frame.2.1⟩
  constructor
  · intro h i hi
    exact ⟨(h i hi).1,(h i hi).2.2⟩
  · intro h i hi
    exact ⟨(h i hi).1,zero _ (h i hi).1,(h i hi).2⟩

/-- Lift the procedure proof to a borrowed region. Other active owners can
    recover exactly the cells they had before the audit. -/
theorem isolation {b : Region.Block UInt64} {a : Region.Handle} {s : Proc.State}
    (m : Borrow.Models b a "used" s) (size : (s.word "cursor").toNat ≤ s.size "codes")
    (slots : 3 ≤ s.size "used") (zero : ∀ i < 3, s.cell "used" i = 0) :
    ∃ u b', Proc.Runs Policy.Translation.program Policy.cl_policy s u ∧
      (u.word "ok" = 1 ↔ validReport s) ∧ Borrow.Effect a b b' := by
  obtain ⟨u,b',run,ok,_,effect⟩ := m.total audit ⟨size,slots,zero⟩
  exact ⟨u,b',run,ok.1,effect⟩

/-- Both the scalar translator and both checked headers carry their original
    source and independently checked emitted representation into this module. -/
theorem translations :
    Visitor.Complete Scalar.Translation.src Scalar.Translation.tokens Scalar.Translation.ast
      Scalar.Translation.native Scalar.Translation.defs Scalar.Translation.termBytes Scalar.Translation.program ∧
    Loops.Certified Bytes.Translation.src Bytes.Translation.emitted Bytes.Translation.program ∧
    Proc.Certified Policy.Translation.src Policy.Translation.emitted Policy.Translation.program :=
  ⟨Scalar.Translation.all_checked,Bytes.Translation.verified,Policy.Translation.verified⟩

end CLean.Self
