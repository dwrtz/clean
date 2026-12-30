import ScanLibrary
namespace CLean.Scan.Tiles

/-- Order is a permutation of the 16-byte blocks in one complete tile.
    An interleaved tile issues instruction j of every block before j+1.
    A pipeline holds the current tile's loads while fetching its successor. -/
structure Plan where
  order : List Nat
  interleave : Bool
  pipeline : Bool
  deriving Repr

def Plan.step (q : Plan) := 16*q.order.length
def Plan.permutation (q : Plan) := decide (q.order.Perm (List.range q.order.length))
def Plan.bounded (q : Plan) := !q.order.isEmpty && q.order.length ≤ 8
def Plan.respects (q : Plan) (b : Pass) :=
  !b.code.any Inst.stateful || q.order == List.range q.order.length

theorem progress (q : Plan) (bound : q.bounded) : 16 ≤ q.step ∧ q.step ≤ 128 := by
  simp [Plan.bounded] at bound
  have : 0 < q.order.length := List.length_pos_iff.mpr bound.1
  unfold Plan.step
  omega

theorem historyOrder (q : Plan) (b : Pass) (safe : q.respects b)
    {seed : UInt8} {r : Nat} (h : Inst.delay seed r ∈ b.code) :
    q.order = List.range q.order.length := by
  have yes : b.code.any Inst.stateful = true := List.any_eq_true.mpr ⟨_,h,rfl⟩
  simpa [Plan.respects,yes] using safe

/-- Addresses denote immutable input vectors. Index o is a slot in the
    tile. A buffer never contains a speculative tail vector. -/
abbrev Buffer := Nat → Nat
def fetch (base : Nat) : Buffer := fun o => base + 16*o

theorem bufferLoad (q : Plan) (ok : q.permutation) (slot : Nat) (live : slot ∈ q.order)
    (reach base n : Nat) (full : base + q.step ≤ n-reach) (limit : n < 2^56)
    (b : Pass) (code : validCode reach 0 b.code) (k j : Nat)
    (use : Inst.load k ∈ b.code) (lane : j < 16) :
    fetch base slot + j + k < n ∧ fetch base slot + 16 < 2^64 := by
  have perm := of_decide_eq_true ok
  have := List.mem_range.mp (perm.mem_iff.mp live)
  unfold Plan.step at full
  exact loads reach 0 _ code _ use _ _ 16 n (by unfold fetch; omega) lane limit

theorem lookahead (q : Plan) (i n reach : Nat) (ok : q.bounded)
    (steady : 2*q.step ≤ n-reach-i) (limit : n < 2^56) :
    i + q.step + q.step ≤ n-reach ∧ i + q.step < 2^64 := by
  have := progress q ok
  omega

/-- At the top of the loop, k counts complete tiles left, including the
    current buffer. These are exactly the fill, lookahead and drain guards. -/
theorem guards (q : Plan) (ok : q.bounded) (n i k t : Nat)
    (small : t < q.step) (remaining : n = i + q.step*k + t) :
    i ≤ n ∧ (q.step ≤ n-i ↔ 0 < k) ∧ (2*q.step ≤ n-i ↔ 1 < k) ∧
    (k = 0 → n-i = t) ∧ (0 < k → n = (i+q.step) + q.step*(k-1) + t) := by
  have := progress q ok
  match k with
  | 0 => simp only [Nat.mul_zero] at remaining; omega
  | 1 => simp only [Nat.mul_one] at remaining; simp; omega
  | k+2 =>
    simp only [show k+2-1 = k+1 by omega, Nat.mul_succ] at *
    omega

/-- The emitter uses these events directly. Slot registers are separate,
    but delay register j is shared across ordered occurrences of row j. -/
def issue {α : Type} (order : List Nat) (xs : List α) (interleave : Bool) :=
  if interleave then xs.flatMap fun x => order.map fun s => (s,x)
  else order.flatMap fun s => xs.map fun x => (s,x)

def project {α : Type} (s : Nat) (events : List (Nat × α)) :=
  events.filterMap fun (i,x) => if i = s then some x else none

private theorem perRow {α : Type} (xs : List Nat) (s : Nat) (x : α)
    (nd : xs.Nodup) (live : s ∈ xs) :
    project s (xs.map fun i => (i,x)) = [x] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases h : a = s
    · subst a
      have absent : project s (xs.map fun i => (i,x)) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        simp only [List.forall_mem_map]
        intro i hi
        simp [show i ≠ s from fun e => nd.1 (e ▸ hi)]
      rw [List.map_cons, project, List.filterMap_cons]
      simp [project] at absent
      simpa [List.filterMap_map, Function.comp_def] using absent
    · have rest := ih nd.2 ((List.mem_cons.mp live).resolve_left (Ne.symm h))
      simp [project, h] at rest ⊢
      exact rest

theorem interleaving {α : Type} (xs : List α) (q : Plan) (ok : q.permutation)
    (s : Nat) (live : s ∈ q.order) : project s (issue q.order xs true) = xs := by
  have nd := (of_decide_eq_true ok).nodup_iff.mpr List.nodup_range
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := perRow q.order s x nd live
    simp only [issue, ↓reduceIte, List.flatMap_cons, project, List.filterMap_append] at *
    rw [ih,head]
    rfl

private theorem serialTrace {α : Type} (xs : List α) (order : List Nat)
    (nd : order.Nodup) (s : Nat) (live : s ∈ order) :
    project s (issue order xs false) = xs := by
  induction order with
  | nil => contradiction
  | cons i order ih =>
    rw [List.nodup_cons] at nd
    simp only [project, issue, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons,List.filterMap_append,List.filterMap_map, Function.comp_def]
    by_cases h : i = s
    · subst i
      have absent : project s (issue order xs false) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        simp only [issue, Bool.false_eq_true, ↓reduceIte, List.forall_mem_flatMap,
          List.forall_mem_map]
        intro j hj x _
        simp [show j ≠ s from fun e => nd.1 (e ▸ hj)]
      simp [project, issue] at absent
      simpa using absent
    · have rest := ih nd.2 ((List.mem_cons.mp live).resolve_left (Ne.symm h))
      simp [project, issue] at rest
      simp [h,rest]

theorem stream {α : Type} (xs : List α) (q : Plan) (ok : q.permutation)
    (s : Nat) (live : s ∈ q.order) :
    project s (issue q.order xs q.interleave) = xs := by
  cases h : q.interleave with
  | true => exact interleaving xs q ok s live
  | false => exact serialTrace xs _ ((of_decide_eq_true ok).nodup_iff.mpr List.nodup_range) s live

/-- Each stream sees the original register values, even when successive
    instructions in its trace have other streams' work between them. -/
theorem registers (q : Plan) (b : Pass) (ok : q.permutation) (p : Bytes)
    (s : Nat) (live : s ∈ q.order) :
    wires p [] ((project s (issue q.order b.code.zipIdx q.interleave)).map Prod.fst) =
      (expand [] b.code).map (signal p) := by
  rw [stream _ q ok s live, List.zipIdx_map_fst]
  exact sharing p [] b.code

/-- Project the actual event stream onto a single SSA row. Even after
    interchange each delay register sees the original sequence of updates. -/
theorem delayEvents (q : Plan) (b : Pass) (safe : q.respects b)
    {seed : UInt8} {r : Nat} (state : Inst.delay seed r ∈ b.code)
    (j : Nat) (live : j < b.code.length) :
    project j ((issue q.order b.code.zipIdx q.interleave).map
      (fun e => (e.2.2, e.1))) = List.range q.order.length := by
  let rev : Plan := ⟨List.range b.code.length, !q.interleave, false⟩
  have swap : (issue q.order b.code.zipIdx q.interleave).map
      (fun e => (e.2.2,e.1)) = issue rev.order q.order rev.interleave := by
    have idx : b.code.zipIdx.map Prod.snd = List.range b.code.length := by
      rw [List.zipIdx_map_snd, List.range_eq_range']
    change _ = issue (List.range b.code.length) _ (!q.interleave)
    rw [← idx]
    cases q.interleave <;> simp only [issue,List.map_flatMap,List.flatMap_map, List.map_map,
      Function.comp_def, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte]
  have good : rev.permutation := by simp [rev,Plan.permutation]
  rw [swap, stream q.order rev good j (List.mem_range.mpr live), historyOrder q b safe state,List.length_range]

def tile (order : List Nat) (p : Bytes) (o : Output) (buf : Buffer) (acc : Nat) :=
  order.foldl (fun a k => block false p o (buf k) a) acc

/-- Any prefix in the chosen order is safe, even before the reordered
    partial sums have rejoined the serial computation. -/
theorem partialBound (slots : List Nat) (p : Bytes) (o : Output)
    (buf : Buffer) (acc done : Nat) (old : acc ≤ 255 + 255*done)
    (live : done + 16*slots.length < 2^56) :
    tile slots p o buf acc ≤ 255 + 255*(done + 16*slots.length) ∧
    tile slots p o buf acc < 2^64 := by
  induction slots generalizing done acc with
  | nil => simp [tile]; omega
  | cons s rest ih =>
    have h := reductionBound o.mode (fun j => (lane p (buf s) j o.term).toNat)
      (fun j => by dsimp; have := (lane p (buf s) j o.term).toNat_lt; omega) 0 16
    have step : block false p o (buf s) acc ≤ 255 + 255*(done+16) := by
      rw [blockExact]
      cases e : o.mode <;> rw [e] at h <;> simp only [Mode.join, Mode.unit] at * <;> omega
    rw [List.length_cons] at live
    have next := ih _ _ step (by omega)
    simp only [tile, List.foldl_cons, List.length_cons] at *
    omega

theorem reorder (q : Plan) (ok : q.permutation) (p : Bytes) (o : Output)
    (buf : Buffer) (acc : Nat) :
    tile q.order p o buf acc = tile (List.range q.order.length) p o buf acc := by
  apply (of_decide_eq_true ok).foldl_eq'
  intro x _ y _ a
  simp only [blockExact]
  cases h : o.mode <;> simp [Mode.join] <;> omega

private theorem consecutive (p : Bytes) (o : Output) (i k count acc rest : Nat) :
    execute true false p o (i+16*(k+count))
      (tile (List.range' k count) p o (fetch i) acc) rest =
    execute true false p o (i+16*k) acc (16*count+rest) := by
  induction count generalizing k acc with
  | zero => simp [tile]
  | succ count ih =>
    rw [List.range'_succ, tile, List.foldl_cons, show k+count.succ=k+1+count by omega]
    rw [show 16*count.succ+rest = (16*count+rest)+16 by omega]
    have h := ih (k+1) (block false p o (fetch i k) acc)
    rw [tile] at h
    rw [h]
    conv => rhs; rw [execute]
    simp [fetch,show i+16*(k+1)=i+16*k+16 by omega]

def serial (q : Plan) (p : Bytes) (o : Output) (i acc tail : Nat) : Nat → Nat
  | 0 => execute true false p o i acc tail
  | k+1 => serial q p o (i+q.step) (tile q.order p o (fetch i) acc) tail k

theorem tiled (q : Plan) (ok : q.permutation) (p : Bytes) (o : Output) (i acc tail k : Nat) :
    serial q p o i acc tail k = execute true false p o i acc (q.step*k+tail) := by
  induction k generalizing i acc with
  | zero => simp [serial]
  | succ k ih =>
    rw [serial, ih, reorder q ok, List.range_eq_range', Nat.mul_succ,
        Nat.add_comm (q.step*k) q.step, Nat.add_assoc]
    simpa only [Plan.step, Nat.zero_add, Nat.mul_zero, Nat.add_zero] using
      consecutive p o i 0 q.order.length acc (q.step*k+tail)

/-- The initial fill is performed only on a nonempty sequence. A steady
    iteration reads the next tile before retiring this one. The last
    buffer drains once, without reading the following tile. -/
def steady (q : Plan) (p : Bytes) (o : Output) (i acc tail : Nat) (cur : Buffer) : Nat → Nat
  | 0 => execute true false p o (i+q.step) (tile q.order p o cur acc) tail
  | k+1 =>
    let next := fetch (i+q.step)
    steady q p o (i+q.step) (tile q.order p o cur acc) tail next k

theorem pipeline (q : Plan) (p : Bytes) (o : Output) (i acc tail k : Nat) :
    steady q p o i acc tail (fetch i) k = serial q p o i acc tail (k+1) := by
  induction k generalizing i acc with
  | zero => rfl
  | succ k ih => rw [steady,ih]; rfl

def dispatch (q : Plan) (p : Bytes) (o : Output) (tail : Nat) : Nat → Nat
  | 0 => execute true false p o 0 o.mode.unit tail
  | k+1 => if q.pipeline then steady q p o 0 o.mode.unit tail (fetch 0) k
           else serial q p o 0 o.mode.unit tail (k+1)

def value (q : Plan) (p : Bytes) (n : Nat) (o : Output) :=
  dispatch q p o (n%q.step) (n/q.step)

theorem equivalent (q : Plan) (ok : q.permutation) (p : Bytes) (n : Nat) (o : Output) :
    value q p n o = o.value p n := by
  have eq (t k : Nat) : dispatch q p o t k = serial q p o 0 o.mode.unit t k := by
    cases k with
    | zero => rfl
    | succ k => simp [dispatch,pipeline]
  rw [value, eq, tiled q ok, Nat.div_add_mod, vectorize]
  · rfl
  · intro h; rw [h]; decide

end CLean.Scan.Tiles
