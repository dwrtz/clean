namespace Epoch
open LF CM CL Project

variable {n : Nat} (w : World n)

-- Permanent ghost log of successful allocations. Each capacity belongs
-- to exactly one generation of a particular shard, even with address reuse.
def issued (i : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => if w.cap i t = w.cap i (t+1) then issued i t else w.cap i (t+1) :: issued i t

theorem identities (i t : Nat) :
    (issued w i t).Nodup ∧ (issued w i t).length = publications w i t ∧
    (∀ a ∈ issued w i t, 0 < a ∧ a ≤ w.cap i t) ∧
    (0 < w.cap i t → w.cap i t ∈ issued w i t) := by
  induction t with
  | zero => simp [issued,publications,World.cap,w.init,Obj.empty]
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have larger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, ih.1⟩, by simp [ih.2.1],?_,by simp⟩
    · have := ih.2.2.1 _ h
      omega
    intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · omega
    · have := ih.2.2.1 a old
      omega

theorem was_issued (i : Nat) {a b : Nat} (le : a ≤ b) (pos : 0 < w.cap i a) :
    w.cap i a ∈ issued w i b := by
  induction le with
  | refl => exact (identities w i a).2.2.2 pos
  | step _ ih =>
    rw [issued]
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

def cost (cap : Nat) := 24 + 16*cap
def bytes (xs : List Nat) := (xs.map cost).sum

theorem sum_bytes (i t : Nat) :
    (w.cap i t = 0 ∧ bytes (issued w i t) = 0 ∧ publications w i t = 0) ∨
    (0 < w.cap i t ∧ bytes (issued w i t) + 272 = 2 * cost (w.cap i t) + 8*publications w i t) := by
  induction t with
  | zero => rw [World.cap,w.init]; exact .inl ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [issued,publications]
    by_cases eq : w.cap i t = w.cap i (t+1)
    · rw [if_pos eq,if_pos eq,← eq]; exact ih
    rw [if_neg eq,if_neg eq]
    have size := ((size_step w i t).resolve_left (Ne.symm eq)).1
    have add : ∀ x xs, bytes (x :: xs) = cost x + bytes xs := by simp [bytes]
    rw [add]
    right
    unfold cost at *
    unfold nextSize at size
    split at size <;> omega

theorem bytes_perm {a b : List Nat} (p : a.Perm b) : bytes a = bytes b := by

  unfold bytes
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

-- The locked list walk keeps exactly the nodes for which the extracted
-- predicate is false. Release order among different sweeps is irrelevant.
structure Book where
  waiting : List Old
  paid : List Old

variable {w} (m : Meter w) (bus : Bus) (i : Nat)

def keep (xs : List Nat) (g : Old) := decide (floorStamp xs ≤ g.tag m)
def sweep (b : Book) (xs : List Nat) : Book :=
  ⟨b.waiting.filter (keep m xs), b.waiting.filter (fun g => !keep m xs g) ++ b.paid⟩
def active (cap : Nat) := if cap = 0 then [] else [cap]
def live (cap : Nat) (b : Book) := active cap ++ b.waiting.map Old.cap
def allCaps (cap : Nat) (b : Book) := live cap b ++ b.paid.map Old.cap

theorem sweep_kept (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).waiting ↔ g ∈ b.waiting ∧ ¬ eligible (g.tag m) xs := by
  simp [sweep,keep,eligible]

theorem sweep_paid (b : Book) (xs : List Nat) (g : Old) :
    g ∈ (sweep m b xs).paid ↔ (g ∈ b.waiting ∧ eligible (g.tag m) xs) ∨ g ∈ b.paid := by
  simp [sweep,keep,eligible]

theorem sweep_perm (b : Book) (xs : List Nat) (cap : Nat) :
    (allCaps cap (sweep m b xs)).Perm (allCaps cap b) := by
  have both := (List.filter_append_perm (keep m xs) b.waiting).map Old.cap
  rw [List.map_append] at both
  simpa only [allCaps,live,sweep,List.map_append,List.append_assoc] using
    (both.append_right (b.paid.map Old.cap)).append_left (active cap)

-- Even if every sampled slot is busy, one pass removes the entire backlog
-- when all observed tickets postdate each retirement. No progress claim
-- is made if an old ticket lingers or no more passes run.
theorem drained {t : Nat} (width : WidthOK n) (b : Book) (s : Scan bus t)
    (fresh : ∀ g ∈ b.waiting, ∀ j, bus.atCut j (s.time j) = 0 ∨
        g.tag m < bus.atCut j (s.time j)) :
    (sweep m b s.values).waiting = [] ∧ (sweep m b s.values).paid = b.waiting ++ b.paid := by
  have ready : ∀ g ∈ b.waiting, g.tag m < floorStamp s.values := by
    intro g mem
    exact (s.exact (no_wrap m width (Nat.le_refl g.bump)).2.2.2).mpr (fresh g mem)
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro g mem
    simp [keep,Nat.not_le.mpr (ready g mem)]
  · have eq : b.waiting.filter (fun g => !keep m s.values g) = b.waiting := by
      apply List.filter_eq_self.mpr
      intro g mem
      simp [keep,Nat.not_le.mpr (ready g mem)]
    simp [sweep,eq]

-- At replacement, record the future bump cut as a ghost field. No sample
-- for a candidate can precede that bump. A stalled writer may hold the
-- lock indefinitely, in which case this shard simply takes no sweep step.
inductive Ledger : Nat → Book → Prop
  | start : Ledger 0 ⟨[],[]⟩
  | same {t b} (before : Ledger t b) (eq : w.cap i t = w.cap i (t+1)) :
      Ledger (t+1) b
  | first {t b} (before : Ledger t b) (zero : w.cap i t = 0) (pos : 0 < w.cap i (t+1)) :
      Ledger (t+1) b
  | retire {t b bump} (before : Ledger t b) (pos : 0 < w.cap i t)
      (larger : w.cap i t < w.cap i (t+1)) (later : t < bump) :
      Ledger (t+1) ⟨⟨w.cap i t,t,bump⟩ :: b.waiting, b.paid⟩
  | collect {t b} (before : Ledger t b) (s : Scan bus t)
      (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j) :
      Ledger t (sweep m b s.values)

variable {m bus i} {t : Nat} {b : Book}

theorem accounted (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Perm (issued w i t) := by
  induction h with
  | start => rw [World.cap,w.init]; exact List.Perm.refl []
  | same _ eq ih => rw [issued,if_pos eq,← eq]; exact ih
  | @first z b _ zero pos ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,zero,Nat.ne_of_gt pos] using ih.cons (w.cap i (z+1))
  | @retire z b _ _ pos larger _ ih =>
    rw [issued,if_neg (by omega)]
    simpa [allCaps,live,active,Nat.ne_of_gt pos,Nat.ne_of_gt (Nat.lt_trans pos larger)]
      using ih.cons (w.cap i (z+1))
  | collect _ s _ ih => exact (sweep_perm m _ _ _).trans ih

theorem retired_valid (h : Ledger m bus i t b) : ∀ g ∈ b.waiting, g.valid w i := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih => exact ih
  | retire _ pos larger later ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨pos,rfl,larger,later⟩
    · exact ih g old
  | collect _ _ _ ih =>
    intro g mem
    exact ih g ((sweep_kept _ _ _ _).mp mem).1

end Epoch
