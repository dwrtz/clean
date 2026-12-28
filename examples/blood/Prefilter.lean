import Search

/- The search is over a single LF-delimited line. The expression is
   svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}. The slow specification starts
   at the left literal. The optimized plan considers suffix starts first.
   All gaps, including the empty gap, are allowed. -/
namespace CLean.Prefilter

abbrev Bytes := List UInt8
def svc : Bytes := [115,118,99,45]
def ms : Bytes := [109,115,61]

def satisfies (line : Bytes) : Prop :=
  ∃ (pre : Bytes) (a b : UInt8) (gap : Bytes) (x y z : UInt8) (post : Bytes),
    line = (pre ++ svc ++ [a,b] ++ gap) ++ ms ++ [x,y,z] ++ post ∧
    Search.Service a.toNat b.toNat ∧ Search.Millis x.toNat y.toNat z.toNat

/-- An AVX2 lane checks 'm' and the first digit. OR with 1 folds '8'
    and '9' into one equality. Exact checks run only on surviving lanes. -/
def probe (first digit : UInt8) : Bool :=
  first == 109 && (digit ||| 1) == 57

def accelerated (line : Bytes) : Prop :=
  ∃ (left : Bytes) (x y z : UInt8) (post : Bytes),
    line = left ++ ms ++ [x,y,z] ++ post ∧
    probe 109 x = true ∧ Search.cl_ms x.toUInt64 y.toUInt64 z.toUInt64 ≠ 0 ∧
    ∃ (pre : Bytes) (a b : UInt8) (gap : Bytes),
      left = pre ++ svc ++ [a,b] ++ gap ∧
      Search.cl_service a.toUInt64 b.toUInt64 ≠ 0

theorem folded (d : UInt8) :
    probe 109 d = true ↔ d.toNat = 56 ∨ d.toNat = 57 := by
  have all : ∀ i : Fin 256, let b := UInt8.ofFin i
      probe 109 b = true ↔ b.toNat = 56 ∨ b.toNat = 57 := by decide +kernel
  exact all d.toFin

theorem service (a b : UInt8) :
    Search.cl_service a.toUInt64 b.toUInt64 ≠ 0 ↔ Search.Service a.toNat b.toNat := by
  simpa only [UInt8.toNat_toUInt64] using
    (show Search.cl_service a.toUInt64 b.toUInt64 ≠ 0 ↔
       Search.Service a.toUInt64.toNat b.toUInt64.toNat by
      rw [← Search.cl_service_spec]; unfold Search.cl_service; split <;> split <;> simp_all
      all_goals split <;> decide)

theorem suffix (x y z : UInt8) :
    (probe 109 x = true ∧ Search.cl_ms x.toUInt64 y.toUInt64 z.toUInt64 ≠ 0) ↔
      Search.Millis x.toNat y.toNat z.toNat := by
  have eq : Search.cl_ms x.toUInt64 y.toUInt64 z.toUInt64 ≠ 0 ↔
      Search.cl_ms x.toUInt64 y.toUInt64 z.toUInt64 = 1 := by
    unfold Search.cl_ms
    repeat' split
    all_goals decide
  rw [eq, Search.cl_ms_spec, folded]
  simp only [UInt8.toNat_toUInt64]
  exact ⟨And.right, fun h => ⟨by unfold Search.Millis at h; omega, h⟩⟩

theorem equivalent (line : Bytes) : accelerated line ↔ satisfies line := by
  constructor
  · rintro ⟨left,x,y,z,post,rfl,hit,latency,pre,a,b,gap,rfl,serviceOK⟩
    exact ⟨pre,a,b,gap,x,y,z,post,rfl,(service a b).mp serviceOK,
      (suffix x y z).mp ⟨hit,latency⟩⟩
  · rintro ⟨pre,a,b,gap,x,y,z,post,rfl,h,k⟩
    have ok := (suffix x y z).mpr k
    exact ⟨_,x,y,z,post,rfl,ok.1,ok.2,pre,a,b,gap,rfl,(service a b).mpr h⟩

/-- Selecting suffixes first preserves output order and multiplicity when
    each line is emitted at most once, even with overlapping matches. -/
theorem ordered (lines : List Bytes) (fast slow : Bytes → Bool)
    (f : ∀ s, fast s = true ↔ accelerated s)
    (g : ∀ s, slow s = true ↔ satisfies s) :
    lines.filter fast = lines.filter slow := by
  have same : fast = slow := funext fun s =>
    Bool.eq_iff_iff.mpr ((f s).trans ((equivalent s).trans (g s).symm))
  rw [same]

/-- Each batch tests 64 legal starts in two vectors of 32 lanes.
    Both the shifted and unshifted loads fit, as do the full predicates. -/
theorem loads (n width pos offset lane : Nat)
    (shift : offset < width) (live : pos + 64 ≤ n - width + 1)
    (index : lane < 64) :
    pos + lane < n ∧ pos + lane + offset < n ∧ pos + lane + width ≤ n := by
  omega

theorem tail (n width pos lane : Nat) (positive : 0 < width)
    (fits : width ≤ n) (live : pos + lane < n - width + 1) :
    pos + lane < n ∧ pos + lane + width ≤ n := by omega

/-- If the left probe is rarer, a count can search forward starting just
    after the first complete left piece on this line. Every pair reachable
    after a later left piece is still reachable after the earliest one. -/
theorem earliest (left right : Nat → Prop) (width first : Nat)
    (hit : left first) (least : ∀ i, left i → first ≤ i) :
    (∃ i j, left i ∧ i + width ≤ j ∧ right j) ↔
    (∃ j, first + width ≤ j ∧ right j) := by
  constructor
  · rintro ⟨i, j, h, before, k⟩
    exact ⟨j, Nat.le_trans (Nat.add_le_add_right (least i h) width) before, k⟩
  · rintro ⟨j, before, k⟩
    exact ⟨first, j, hit, before, k⟩

/-- Each probe sampled by the planner, including its shifted load, fits
    when the sample is bounded by the wider of the two pieces. -/
theorem sample (n a b pos lane shift : Nat) (fits : max a b ≤ n)
    (live : pos + 64 ≤ n - max a b + 1) (index : lane < 64)
    (offset : shift < a ∨ shift < b) :
    pos + lane + shift < n ∧ pos + lane + a ≤ n ∧ pos + lane + b ≤ n := by omega

end CLean.Prefilter
