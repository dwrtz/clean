
namespace CLean.Five
open Short Simd Count

structure Obligations (a : Plan) : Prop where
  block : a.limit = 68
  bounded : Probe.inBounds a.all 5
  aligned : Probe.aligned a.all
  covers : Probe.covers a.all 5
  incoming : a.borrow.read true = true
  guardCarry : a.gate.carries
  vectors : a.gate.complete

private theorem fiveMasks (x : Input) (ok : Allowed x) (i : Nat) :
    mask .hit (marks x i 64) = pack 64 (fun j => hit x (i+j)) ∧
    mask .lf (marks x i 64) = pack 64 (fun j => lf x (i+j)) := by
  have w : 0 < x.w := by rw [ok.width]; decide
  have disjoint (k : Nat) (h : hit x k = true) : x.text k ≠ 10 := by
    have := List.all_eq_true.mp h 0 (List.mem_range.mpr w)
    simp at this
    rw [this]
    exact (ok.literal 0 w).1
  constructor <;> rw [maskBits] <;> congr 1 <;> funext j
  · cases e : hit x (i+j)
    · simp [mark,e]; split <;> decide
    · simp [mark,e,disjoint _ e]
  · unfold mark lf
    by_cases h : x.text (i+j) = 10 <;> simp [h]
    rw [beq_eq_false_iff_ne.mpr h]; split <;> decide

theorem matchesAll {a : Plan} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (i k : Nat) : Probe.eval a.all x.text x.key i k = hit x (i+k) := by
  rw [Probe.evalExact valid.bounded valid.aligned valid.covers, hit, ok.width]

/-- An unsuccessful prefix cannot be rescued by later comparisons.
    The incoming state must be empty even when the first probe failed. -/
theorem skip {a : Plan} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (i : Nat) (p : Bool) (skips : a.gate.skip p 5 (Probe.eval a.first x.text x.key i)) :
    scan p (marks x i 64) = (0,p) := by
  obtain ⟨hp, none⟩ := skipExact valid.guardCarry valid.vectors skips
  rw [hp]
  apply noHits
  intro k hk
  rw [← matchesAll valid x ok]
  exact Probe.prefixFalse _ _ _ _ _ _ (none k hk)

theorem stepExact {a : Plan} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (i : Nat) (p : Bool) : step a x i p = scan p (marks x i 64) := by
  unfold step
  dsimp only
  split
  · exact (skip valid x ok i p (by assumption)).symm
  have hits : (fun k => Probe.eval a.first x.text x.key i k &&
      Probe.eval a.after x.text x.key i k) = (fun k => hit x (i+k)) := by
    funext k
    rw [← matchesAll valid x ok]
    simp only [Plan.all, Probe.eval, List.all_append]
  have nl : (fun k => load x.text i k == 10) = (fun k => lf x (i+k)) := rfl
  have len := size x i 64
  obtain ⟨ha,hb⟩ := fiveMasks x ok i
  rw [hits, nl, fusedPack, fusedPack, ← ha, ← hb, keep valid.incoming, word _ len]
  have bd (m : Mark) : mask m (marks x i 64) < 2^64 := by
    rw [maskBits]; exact bound _ _
  rw [armExact p _ _ (bd _) (bd _)]
  dsimp only [subborrow]
  rw [popWord _ len]

/-- The shared scalar code is width independent. Its original public
    theorem stops at four, so discharge the read and total bounds here. -/
theorem suffix (x : Input) (ok : Allowed x) (k i total : Nat) (p : Bool)
    (span : i+k = x.n) (acc : total ≤ i) :
    Tail helpers x i total p (total + lines x i p k) := by
  have limit := ok.length
  induction k generalizing i total p with
  | zero =>
    rw [Nat.add_zero] at span
    subst i
    rw [lines]
    exact .done (by change total + p.toNat < 2^64; have := p.toNat_le; omega)
  | succ k ih =>
    have gain : (tick x i p).1 ≤ 1 := by
      unfold tick
      split
      · exact p.toNat_le
      · split <;> exact Nat.zero_le _
    have next : total + lines x i p (k+1) =
        total + (tick x i p).1 + lines x (i+1) (tick x i p).2 k := by
      rw [lines,tick]
      by_cases h : x.text i = 10
      · simp [h, Nat.add_assoc]
      · by_cases enough : x.w ≤ x.n-i
        · simp [h,enough,occurs,show i+x.w ≤ x.n by omega,scalarBytes]
        · simp [h,enough,occurs,show ¬ i+x.w ≤ x.n by omega]
    rw [next]
    exact .next (by omega) (by intros; omega) (by omega) (ih _ _ _ (by omega) (by omega))

theorem scanExact {a : Plan} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (k i total : Nat) (p : Bool) (span : i+k = x.n) (acc : total ≤ i) :
    Run a x i total p (total + lines x i p k) := by
  have limit := ok.length
  have width := ok.width
  have block := valid.block
  by_cases enough : a.limit ≤ x.n-i
  · have reads : Reads a x i := by
      refine ⟨?_,by omega,by omega⟩
      intro q h
      obtain ⟨off, idx⟩ := Probe.bounds valid.bounded q h
      exact ⟨by omega, by intros; omega⟩
    have gain : (step a x i p).1 ≤ 64 := by
      rw [stepExact valid x ok]
      exact Nat.le_trans (scanBound _ _) (Nat.le_of_eq (size x i 64))
    have splitAt := cut x i 64 (k-64) p (by omega)
    rw [← stepExact valid x ok, Nat.add_sub_of_le (by omega : 64 ≤ k)] at splitAt
    rw [splitAt, ← Nat.add_assoc]
    exact .more (by omega) enough reads (by omega)
      (scanExact valid x ok (k-64) _ _ _ (by omega) (by omega))
  · apply Run.stop (by omega) (by omega)
    rw [show {x with w := 5} = x by rw [← width]]
    exact suffix x ok k i total p span acc
termination_by k
decreasing_by omega

theorem certify (a : Plan) (scalar neon code : String)
    (s : helpers.scalar = scalar) (n : helpers.vector = neon)
    (v : a.render = code) (valid : Obligations a) : Contract scalar neon code := by
  refine ⟨s,n,a,v,?_⟩
  intro x ok
  have tail := suffix x ok x.n 0 0 false (by simp) (by decide)
  have run := scanExact valid x ok x.n 0 0 false (by simp) (by decide)
  simpa only [reference, Nat.zero_add] using And.intro tail run

end CLean.Five
