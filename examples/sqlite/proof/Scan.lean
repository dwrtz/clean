import Masks
import Tail

/-!
The scan operates on a live contiguous span of bytes, with a 32-bit C int
length and unsigned accumulator. An access records a load and its updates.
A vector containing a zero is loaded, then consumed by the scalar loop from
the same address. An empty span performs no load. The scalar increment is
the actual definition generated from tail.c by CLean.
-/
namespace SQLite.Scan
open SQLite.Length

def scalarDelta (prev : Bool) (b : UInt8) : Nat :=
  (Tail.cl_step (UInt64.ofNat prev.toNat) b.toUInt64).toUInt32.toNat

theorem scalarStep (prev : Bool) (b : UInt8) (nonzero : b ≠ 0) :
    scalarDelta prev b = contribution prev b := by
  rw [scalarDelta, Tail.cl_step_spec, contribution, if_neg nonzero]
  cases prev <;> simp [continuation, UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt,
    UInt8.le_iff_toNat_le]
  repeat' split
  all_goals first | rfl | omega

/-- Integer promotion of the byte before the scalar right shift produces
    exactly zero or one, so assigning to the unsigned carry is lossless. -/
theorem scalarCarry (b : UInt8) :
    (Int32.ofNat b.toNat >>> 7).toInt = ((Masks.sign b).toNat : Int) := by
  have all : ∀ i : Fin 256, let x := UInt8.ofFin i
      (Int32.ofNat x.toNat >>> 7).toInt = ((Masks.sign x).toNat : Int) := by decide +kernel
  exact all b.toFin

structure Access where
  index : Nat
  total : Nat
  width : Nat
  taken : Nat
  added : Nat

structure Result where
  value : Nat
  loads : List Access

def Access.thenDo (a : Access) (r : Result) : Result := ⟨r.value,a :: r.loads⟩

def scalar (i total : Nat) (prev : Bool) : List UInt8 → Result
  | [] => ⟨total,[]⟩
  | b :: bs =>
    if b = 0 then ⟨total,[⟨i,total,1,0,0⟩]⟩
    else
      let delta := scalarDelta prev b
      Access.thenDo ⟨i,total,1,1,delta⟩ (scalar (i+1) (total+delta) (Masks.sign b) bs)

/-- The 64-lane kernel enables exactly the remaining 1..63 bytes. A zero
    in any enabled lane restarts the scalar scan at the original address.
    On success the entire suffix is counted and no carry is needed. -/
def finish (width i total : Nat) (prev : Bool) (xs : List UInt8) : Result :=
  if width = 64 ∧ 0 < xs.length ∧ xs.length < 64 then
    match Masks.block prev xs with
    | none => Access.thenDo ⟨i,total,xs.length,0,0⟩ (scalar i total prev xs)
    | some (n,_) => ⟨total+n,[⟨i,total,xs.length,xs.length,n⟩]⟩
  else scalar i total prev xs

/-- Positive width is a compile-time precondition. A guard also makes the
    mathematical function total for zero width (scalar only). -/
def scan (width i total : Nat) (prev : Bool) (xs : List UInt8) : Result :=
  if 0 < width ∧ width ≤ xs.length then
    match Masks.block prev (xs.take width) with
    | none => Access.thenDo ⟨i,total,width,0,0⟩ (scalar i total prev xs)
    | some (n,bit) =>
        Access.thenDo ⟨i,total,width,width,n⟩
          (scan width (i+width) (total+n) (bit == 1) (xs.drop width))
  else finish width i total prev xs
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

def run (width : Nat) (xs : List UInt8) := (scan width 0 0 false xs).value

/-- The first load of a partial final vector has width exactly equal
    to the number of remaining bytes, including on the NUL path. -/
theorem tailLoad (i total : Nat) (prev : Bool) (xs : List UInt8)
    (positive : 0 < xs.length) (short : xs.length < 64) :
    scan 64 i total prev xs =
      if 0 ∈ xs then Access.thenDo ⟨i,total,xs.length,0,0⟩ (scalar i total prev xs)
      else ⟨total + count prev xs,[⟨i,total,xs.length,xs.length,count prev xs⟩]⟩ := by
  rw [scan, if_neg (by omega), finish, if_pos ⟨rfl,positive,short⟩,
    Masks.correct prev xs positive (Nat.le_of_lt short)]
  by_cases nul : 0 ∈ xs <;> simp only [nul, if_true, if_false]

/-- All addressed lanes are in the original span. Both machine updates
    represent the corresponding mathematical operations, without wrap. -/
structure Safe (n : Nat) (a : Access) : Prop where
  available : 0 < a.width ∧ a.width ≤ n - a.index
  read : ∀ j < a.width, a.index + j < n
  advance : a.taken ≤ a.width ∧ a.index + a.taken ≤ n
  subtotal : a.total ≤ a.index ∧ a.added ≤ a.taken ∧
    a.total + a.added ≤ a.index + a.taken
  update : (UInt32.ofNat a.total + UInt32.ofNat a.added).toNat = a.total + a.added
  remaining : (Int32.ofNat (n - a.index) - Int32.ofNat a.taken).toInt =
    ((n - (a.index + a.taken) : Nat) : Int)

theorem progress {n i total width taken added : Nat} (small : n < 2^31)
    (acc : total ≤ i) (positive : 0 < width) (space : i + width ≤ n)
    (step : taken ≤ width) (delta : added ≤ taken) :
    Safe n ⟨i,total,width,taken,added⟩ := by
  refine ⟨⟨positive, by dsimp; omega⟩, ?_, ⟨step,by dsimp; omega⟩,
    ⟨acc,delta,by dsimp; omega⟩,?_,?_⟩
  · dsimp; intro j hj; omega
  · dsimp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    omega
  · dsimp
    have a := Int32.toInt_ofNat_of_lt (show n - i < 2^31 by omega)
    have b := Int32.toInt_ofNat_of_lt (show taken < 2^31 by omega)
    rw [Int32.toInt_sub_of_le, a, b]
    · omega
    · rw [Int32.le_iff_toInt_le, Int32.toInt_zero, b]; omega
    · rw [Int32.le_iff_toInt_le, a, b]; omega

private def Spec (n total : Nat) (prev : Bool) (xs : List UInt8) (r : Result) :=
  r.value = total + count prev xs ∧ ∀ a ∈ r.loads, n < 2^31 → Safe n a

private theorem record {n total : Nat} {prev : Bool} {xs : List UInt8}
    {a : Access} {r : Result} (safe : n < 2^31 → Safe n a)
    (value : r.value = total + count prev xs) (rest : ∀ e ∈ r.loads, n < 2^31 → Safe n e) :
    Spec n total prev xs (a.thenDo r) := by
  exact ⟨value, fun e he => (List.mem_cons.mp he).elim (fun eq => eq.symm ▸ safe) (rest e)⟩

private theorem scalarSpec (n i total : Nat) (prev : Bool) (xs : List UInt8)
    (span : i + xs.length = n) (acc : total ≤ i) :
    Spec n total prev xs (scalar i total prev xs) := by
  induction xs generalizing i total prev with
  | nil => simp [Spec,scalar,count]
  | cons b bs ih =>
    rw [List.length_cons] at span
    rw [scalar]
    split
    · rename_i zero
      simp only [Spec,count,zero,if_true,Nat.add_zero,List.mem_singleton,forall_eq]
      exact ⟨trivial,fun small => progress small acc (by decide) (by omega) (by decide) (by decide)⟩
    · rename_i nz
      have delta : scalarDelta prev b ≤ 1 := by
        rw [scalarStep prev b nz, contribution, if_neg nz]
        split <;> decide
      obtain ⟨v,events⟩ := ih (i+1) (total+scalarDelta prev b) (Masks.sign b)
        (by omega) (by omega)
      refine record (fun small => progress small acc (by decide) (by omega) (by decide) delta) ?_ events
      rw [v, count, if_neg nz, Masks.highBit, scalarStep prev b nz, Nat.add_assoc]

private theorem finishSpec (width n i total : Nat) (prev : Bool) (xs : List UInt8)
    (span : i + xs.length = n) (acc : total ≤ i) :
    Spec n total prev xs (finish width i total prev xs) := by
  rw [finish]
  split
  · rename_i enabled
    obtain ⟨_,positive,short⟩ := enabled
    rw [Masks.correct prev xs positive (Nat.le_of_lt short)]
    by_cases nul : 0 ∈ xs
    · rw [if_pos nul]
      obtain ⟨v,events⟩ := scalarSpec n i total prev xs span acc
      exact record (fun small => progress small acc positive (Nat.le_of_eq span)
        (Nat.zero_le _) (by decide)) v events
    · rw [if_neg nul]
      simp only [Spec,List.mem_singleton,forall_eq]
      exact ⟨trivial,fun small => progress small acc positive (Nat.le_of_eq span)
        (Nat.le_refl _) (bound prev xs)⟩
  · exact scalarSpec n i total prev xs span acc

private theorem spec (width n i total : Nat) (prev : Bool) (xs : List UInt8)
    (positive : 0 < width) (fits : width ≤ 64)
    (span : i + xs.length = n) (acc : total ≤ i) :
    Spec n total prev xs (scan width i total prev xs) := by
  rw [scan]
  split
  · rename_i enough
    have len : (xs.take width).length = width := by
      rw [List.length_take, Nat.min_eq_left enough.2]
    have pos : 0 < (xs.take width).length := by omega
    have limit : (xs.take width).length ≤ 64 := by omega
    cases h : Masks.block prev (xs.take width) with
    | none =>
      obtain ⟨v,events⟩ := scalarSpec n i total prev xs span acc
      exact record (fun small => progress small acc positive (by omega)
        (by omega) (by decide)) v events
    | some pair =>
      rcases pair with ⟨delta,bit⟩
      have gain : delta ≤ width := by
        rw [Masks.correct prev _ pos limit] at h
        split at h
        · contradiction
        · have eq := (Prod.mk.inj (Option.some.inj h)).1
          rw [← eq]
          exact Nat.le_trans (bound _ _) (Nat.le_of_eq len)
      have rest := spec width n (i+width) (total+delta) (bit == 1) (xs.drop width)
        positive fits (by rw [List.length_drop]; omega) (by omega)
      refine record (fun small => progress small acc positive (by omega)
        (Nat.le_refl _) gain) ?_ rest.2
      have stitch := Masks.append prev (xs.take width) (xs.drop width) pos limit
      rw [h, List.take_append_drop] at stitch
      rw [rest.1, Nat.add_assoc, ← stitch]
  · exact finishSpec width n i total prev xs span acc
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

/-- The repeated, fixed-width scan and the generated scalar fallback agree
    with the pointer difference on every byte sequence. -/
theorem correct (width : Nat) (xs : List UInt8) (positive : 0 < width) (fits : width ≤ 64) :
    run width xs = upstream xs := by
  rw [run, (spec width xs.length 0 0 false xs positive fits (by simp) (by decide)).1,
    Nat.zero_add, equivalent]

/-- The C precondition on n suffices for all vector loads, the scalar tail,
    all index and count updates, and the final signed return conversion. -/
theorem bounds (width : Nat) (xs : List UInt8) (positive : 0 < width)
    (fits : width ≤ 64) (small : xs.length < 2^31) :
    (∀ a ∈ (scan width 0 0 false xs).loads, Safe xs.length a) ∧
    run width xs ≤ xs.length ∧
    (Int32.ofNat (run width xs)).toInt = (upstream xs : Int) := by
  have loaded := spec width xs.length 0 0 false xs positive fits (by simp) (by decide)
  have cap : run width xs ≤ xs.length := by
    rw [correct width xs positive fits, equivalent]
    exact bound _ _
  exact ⟨fun a ha => loaded.2 a ha small, cap,
    (Int32.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt cap small)).trans
      (congrArg Int.ofNat (correct width xs positive fits))⟩

end SQLite.Scan
