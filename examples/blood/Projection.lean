import Query

/- The fast path supplies checked digit spans and resolved field indices.
   Model the decimal loop and selection using the generated C functions.
   JSON recognition, field resolution and rendering are host operations. -/
namespace CLean.Projection

def Digits (xs : List UInt8) : Prop :=
  ∀ b ∈ xs, 48 ≤ b.toNat ∧ b.toNat ≤ 57

def Valid (xs : List UInt8) : Prop :=
  1 ≤ xs.length ∧ xs.length ≤ 15 ∧ Digits xs

def number (xs : List UInt8) : UInt64 :=
  xs.foldl (fun x b => Query.cl_decimal x b.toUInt64) 0

def decimal (xs : List UInt8) : Nat :=
  xs.foldl (fun x b => x * 10 + (b.toNat - 48)) 0

/-- After k digits the accumulator is strictly below 10^k. Every
    multiplication and addition is exact, including the fifteenth step. -/
private theorem fold_exact (xs : List UInt8) (k : Nat) (x : UInt64)
    (digits : Digits xs) (room : k + xs.length ≤ 15) (small : x.toNat < 10^k) :
    let y := xs.foldl (fun a b => Query.cl_decimal a b.toUInt64) x
    y.toNat = xs.foldl (fun a b => a*10 + (b.toNat - 48)) x.toNat ∧
    y.toNat < 10^(k + xs.length) := by
  induction xs generalizing k x with
  | nil => exact ⟨rfl, small⟩
  | cons b bs ih =>
    rw [List.length_cons] at room
    obtain ⟨lo,hi⟩ := digits b (by simp)
    have bound : x.toNat < 10^14 :=
      Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    have step : (Query.cl_decimal x b.toUInt64).toNat = x.toNat*10 + (b.toNat - 48) := by
      simpa only [UInt8.toNat_toUInt64] using Query.cl_decimal_spec x b.toUInt64 bound
        (by simpa only [UInt8.toNat_toUInt64] using lo)
        (by simpa only [UInt8.toNat_toUInt64] using hi)
    have next : (Query.cl_decimal x b.toUInt64).toNat < 10^(k+1) := by
      rw [step, Nat.pow_succ]
      omega
    have tail : Digits bs := fun d hd => digits d (List.mem_cons_of_mem b hd)
    have proof := ih (k+1) _ tail (by omega) next
    simpa only [List.foldl_cons, List.length_cons, step,
      show k + 1 + bs.length = k + (bs.length + 1) by omega] using proof

theorem decimal_exact (xs : List UInt8) (valid : Valid xs) :
    (number xs).toNat = decimal xs ∧ decimal xs < 10^15 ∧ decimal xs < 2^53 := by
  obtain ⟨eq,small⟩ := fold_exact xs 0 0 valid.2.2 (by simpa using valid.2.1) (by decide)
  have limit : 10^(0+xs.length) ≤ 10^15 := Nat.pow_le_pow_right (by decide) (by simpa using valid.2.1)
  have exactValue : (number xs).toNat = decimal xs := eq
  have bound : (number xs).toNat < 10^15 := Nat.lt_of_lt_of_le small limit
  omega

def selected (key cutoff : List UInt8) : Bool :=
  Query.cl_ge (number key) (number cutoff) != 0

theorem threshold (key cutoff : List UInt8) (hk : Valid key) (hc : Valid cutoff) :
    selected key cutoff = decide (decimal cutoff ≤ decimal key) := by
  apply Bool.eq_iff_iff.mpr
  simp [selected, Query.cl_ge_spec, (decimal_exact key hk).1, (decimal_exact cutoff hc).1]

/-- A single output is appended for each passing row. The projection can
    select one field or any ordered list of resolved columns. -/
def collect {α β : Type} (key : α → List UInt8) (project : α → β)
    (cutoff : List UInt8) (out : List β) (row : α) : List β :=
  if selected (key row) cutoff then out ++ [project row] else out

theorem ordered {α β : Type} (key : α → List UInt8) (project : α → β)
    (cutoff : List UInt8) (rows : List α) (prior : List β)
    (hc : Valid cutoff) (ok : ∀ row ∈ rows, Valid (key row)) :
    rows.foldl (collect key project cutoff) prior =
      prior ++ (rows.filter (fun r => decide (decimal cutoff ≤ decimal (key r)))).map project := by
  induction rows generalizing prior with
  | nil => simp
  | cons row rows ih =>
    have tail := fun r (h : r ∈ rows) => ok r (List.mem_cons_of_mem row h)
    rw [List.foldl_cons, ih _ tail, collect, threshold _ _ (ok row (by simp)) hc]
    by_cases hit : decimal cutoff ≤ decimal (key row) <;> simp [hit, List.append_assoc]

/-- The one-past offset and every accessed byte have exact size_t
    representations. The last byte is strictly below the capacity. -/
def Within (base n cap : UInt64) : Prop :=
  (base+n).toNat = base.toNat+n.toNat ∧ (base+n).toNat ≤ cap.toNat ∧
    ∀ i : UInt64, i < n →
      (base+i).toNat = base.toNat+i.toNat ∧ (base+i).toNat < cap.toNat

private theorem within (base n cap : UInt64) (fits : base.toNat+n.toNat ≤ cap.toNat) :
    Within base n cap := by
  have := cap.toNat_lt
  simp only [Within, UInt64.toNat_add, UInt64.lt_iff_toNat_lt]
  exact ⟨by omega, by omega, fun i lt => ⟨by omega, by omega⟩⟩

/-- The put guard admits exactly those appends that fit, including an
    empty append at full capacity. memcpy requires disjoint live spans. -/
theorem put (size used n source atByte : UInt64) (inv : used ≤ size)
    (live : atByte.toNat + n.toNat ≤ source.toNat) :
    (¬ n > size-used ↔ used.toNat + n.toNat ≤ size.toNat) ∧
    (¬ n > size-used → Within used n size ∧ Within atByte n source) := by
  have guard : ¬ n > size-used ↔ used.toNat + n.toNat ≤ size.toNat := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ inv]
    have := UInt64.le_iff_toNat_le.mp inv
    omega
  exact ⟨guard, fun ok => ⟨within _ _ _ (guard.mp ok), within _ _ _ live⟩⟩

/-- Signed byte comparisons after wrapping lane addition. -/
theorem digitLane (x : UInt8) :
    (x + 80).toInt8.toInt < -118 ↔ 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
  have all : ∀ i : Fin 256, let b := UInt8.ofFin i
      (b + 80).toInt8.toInt < -118 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by decide +kernel
  exact all x.toFin

theorem stringLane (x : UInt8) :
    (x + 1).toInt8.toInt < 33 ↔ x.toNat < 32 ∨ 127 ≤ x.toNat := by
  have all : ∀ i : Fin 256, let b := UInt8.ofFin i
      (b + 1).toInt8.toInt < 33 ↔ b.toNat < 32 ∨ 127 ≤ b.toNat := by decide +kernel
  exact all x.toFin

/-- After a prefix of at most 16 bytes there is space for a 16-byte
    digit probe. The string scanner checks each 32-byte load separately. -/
theorem probes (pos width n : Nat) (live : pos + 32 ≤ n) (bounded : width ≤ 16) :
    pos + 16 ≤ n ∧ pos + width + 16 ≤ n ∧ pos + width + 1 ≤ n := by omega

/-- Resolving columns for four rows in parallel leaves row order intact if
    they commit in input order. The rest can use the scalar path. -/
theorem batch {α β : Type} (key : α → List UInt8) (project : α → β)
    (cutoff : List UInt8) (a b c d : α) (rest : List α) (prior : List β)
    (hc : Valid cutoff) (ok : ∀ row ∈ a :: b :: c :: d :: rest, Valid (key row)) :
    let f := collect key project cutoff
    rest.foldl f ([a,b,c,d].foldl f prior) =
      prior ++ ((a :: b :: c :: d :: rest).filter
        (fun r => decide (decimal cutoff ≤ decimal (key r)))).map project := by
  exact ordered key project cutoff (a :: b :: c :: d :: rest) prior hc ok

/-- A 32-byte brace probe centered on the first row's learned width
    fits entirely in the remaining input under the two window guards. -/
theorem hint (pos width n lane : Nat) (wide : 16 ≤ width)
    (live : pos + width + 16 ≤ n) (index : lane < 32) :
    pos ≤ pos + (width - 16) + lane ∧ pos + (width - 16) + lane < n := by omega

/-- Each lane can recover its own original position even if a preceding
    lane changed the cached prefix length after whitespace repair. -/
theorem recover (start oldWidth resolved n : Nat)
    (live : start + 32 ≤ n) (width : oldWidth ≤ 16)
    (fresh : resolved + 16 ≤ n) :
    start + oldWidth - oldWidth = start ∧ start + oldWidth ≤ n ∧
    ∀ lane < 16, resolved + lane < n := by
  refine ⟨by omega, by omega, ?_⟩
  intro lane near
  omega

/-- With both 16-byte spans live, an overlapping sequence of short
    appends can advance by the logical length without exposing padding. -/
theorem shortCopy (src input used capacity width lane : Nat)
    (live : src + 16 ≤ input) (room : used + 16 ≤ capacity)
    (short : width ≤ 16) (index : lane < 16) :
    src + lane < input ∧ used + lane < capacity ∧ used + width ≤ capacity ∧
    (used + lane < used + width ↔ lane < width) := by omega

end CLean.Projection
