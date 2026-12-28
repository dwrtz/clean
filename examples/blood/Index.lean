import Init

namespace CLean.Index

abbrev Bytes := Nat → UInt8
abbrev Gram := UInt8 × UInt8 × UInt8

def gram (data : Bytes) (i : Nat) : Gram :=
  (data i, data (i+1), data (i+2))

/-- The regular triple starts plus the final, possibly overlapping triple. -/
def selected (width off : Nat) : Prop :=
  off + 3 ≤ width ∧ (off % 3 = 0 ∨ off + 3 = width)

theorem cover (width i : Nat) (long : 3 ≤ width) (inside : i < width) :
    ∃ off, selected width off ∧ off ≤ i ∧ i < off + 3 := by
  by_cases fits : 3 * (i / 3) + 3 ≤ width
  · exact ⟨3 * (i / 3), ⟨fits, Or.inl (by omega)⟩, by omega, by omega⟩
  · exact ⟨width - 3, ⟨by omega, Or.inr (by omega)⟩, by omega, by omega⟩

theorem bounds (n pos width off k : Nat) (live : pos + width ≤ n)
    (use : selected width off) (lane : k < 3) :
    off + k < width ∧ pos + off + k < n ∧ pos + off + 3 ≤ n := by
  unfold selected at use
  omega

/-- The index encodes only ASCII 32 through 126. -/
def printable (b : UInt8) : Prop := 32 ≤ b.toNat ∧ b.toNat < 127

def allowed (g : Gram) : Prop := printable g.1 ∧ printable g.2.1 ∧ printable g.2.2

def key (g : Gram) : Nat :=
  ((g.1.toNat - 32) * 95 + (g.2.1.toNat - 32)) * 95 + (g.2.2.toNat - 32)

theorem keyRange (g : Gram) (good : allowed g) : key g < 95 * 95 * 95 := by
  unfold key
  unfold allowed printable at good
  omega

theorem unique (a b : Gram) (ha : allowed a) (hb : allowed b)
    (eq : key a = key b) : a = b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨u,v,w⟩
  simp only [allowed, printable, key, Prod.mk.injEq] at *
  simp only [← UInt8.toNat_inj]
  omega

/-- Exactness is local to one row and the keys the builder actually
    indexes. Raw positions are absolute byte offsets. -/
def exactPostings (index : Nat → List Nat) (data : Bytes) (start stop : Nat) : Prop :=
  ∀ g, allowed g → ∀ atPos, start ≤ atPos → atPos + 3 ≤ stop →
    (atPos ∈ index (key g) ↔ gram data atPos = g)

def matchesAt (data pat : Bytes) (stop pos width : Nat) : Prop :=
  pos + width ≤ stop ∧ ∀ i < width, data (pos+i) = pat i

/-- The row bound matters even when each triple is valid on its own.
    Adjacent files can meet without an intervening newline. -/
theorem literal (index : Nat → List Nat) (data pat : Bytes) (start stop pos width : Nat)
    (exactIndex : exactPostings index data start stop)
    (long : 3 ≤ width) (within : start ≤ pos)
    (ascii : ∀ i < width, printable (pat i)) :
    (pos + width ≤ stop ∧
      ∀ off, selected width off → pos+off ∈ index (key (gram pat off))) ↔
    matchesAt data pat stop pos width := by
  have query (live : pos + width ≤ stop) (off : Nat) (use : selected width off) :
      pos+off ∈ index (key (gram pat off)) ↔ gram data (pos+off) = gram pat off := by
    unfold selected at use
    exact exactIndex _ ⟨ascii _ (by omega), ascii _ (by omega), ascii _ (by omega)⟩ _
      (by omega) (by omega)
  constructor
  · rintro ⟨live, hits⟩
    refine ⟨live, ?_⟩
    intro i hi
    obtain ⟨off, use, lo, high⟩ := cover width i long hi
    have eq := (query live off use).mp (hits off use)
    simp only [gram, Prod.mk.injEq] at eq
    rcases (show i = off ∨ i = off+1 ∨ i = off+2 by omega) with rfl | rfl | rfl
    · exact eq.1
    · rw [← Nat.add_assoc]; exact eq.2.1
    · rw [← Nat.add_assoc]; exact eq.2.2
  · rintro ⟨live, same⟩
    refine ⟨live, ?_⟩
    intro off use
    apply (query live off use).mpr
    unfold selected at use
    simp only [gram, Prod.mk.injEq, Nat.add_assoc]
    exact ⟨same _ (by omega), same _ (by omega), same _ (by omega)⟩

/-- Skip postings strictly below the next position required by a query. -/
def seek (target : Nat) (postings : List Nat) : List Nat :=
  postings.dropWhile (fun k => decide (k < target))

theorem retain (target k : Nat) (postings : List Nat) (needed : target ≤ k) :
    k ∈ seek target postings ↔ k ∈ postings := by
  unfold seek
  induction postings with
  | nil => simp
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    by_cases lt : x < target
    · have ne : k ≠ x := by omega
      simp [lt, ih, ne]
    · simp [lt]

/-- On a sorted list, checking the cursor's head after seeking suffices. -/
theorem cursor (target : Nat) (postings : List Nat)
    (sorted : postings.Pairwise (· ≤ ·)) :
    (seek target postings).head? = some target ↔ target ∈ postings := by
  unfold seek
  induction postings with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨least, tail⟩ := List.pairwise_cons.mp sorted
    rw [List.dropWhile_cons]
    by_cases lt : x < target
    · have ne : target ≠ x := by omega
      simp [lt, ih tail, ne]
    · simp only [decide_eq_true_eq, if_neg lt, List.head?_cons,
        Option.some.injEq, List.mem_cons]
      constructor
      · exact fun eq => Or.inl eq.symm
      · rintro (eq | hit)
        · exact eq.symm
        · have bound := least _ hit
          omega

/-- Advancing the second posting list for one start preserves every
    later test at that fixed offset, even when this start fails. -/
theorem advance (pos shift : Nat) (future postings : List Nat)
    (ordered : (pos :: future).Pairwise (· ≤ ·))
    (sorted : postings.Pairwise (· ≤ ·)) :
    ((seek (pos+shift) postings).head? = some (pos+shift) ↔ pos+shift ∈ postings) ∧
    ∀ next ∈ future, next+shift ∈ seek (pos+shift) postings ↔ next+shift ∈ postings := by
  refine ⟨cursor _ _ sorted, ?_⟩
  intro next hit
  have le := (List.pairwise_cons.mp ordered).1 next hit
  exact retain _ _ _ (by omega)

/-- One row satisfies a two-piece query exactly when the earliest left
    occurrence ends no later than the latest right occurrence starts.
    Both posting sets refer to complete occurrences within their rows. -/
theorem pair (line : Nat → Nat) (left right : Nat → Prop) (row width first last : Nat)
    (a : left first) (aRow : line first = row)
    (b : right last) (bRow : line last = row)
    (least : ∀ i, left i → line i = row → first ≤ i)
    (greatest : ∀ j, right j → line j = row → j ≤ last) :
    (∃ i j, left i ∧ right j ∧ line i = row ∧ line j = row ∧ i + width ≤ j) ↔
    first + width ≤ last := by
  constructor
  · rintro ⟨i,j,hi,hj,ri,rj,disjoint⟩
    have lo := least i hi ri
    have high := greatest j hj rj
    omega
  · exact fun ok => ⟨first,last,a,b,aRow,bRow,ok⟩

end CLean.Index
