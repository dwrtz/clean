
namespace CLean.Compact
open Simd Short Count Adaptive

structure Valid (a : Plan) : Prop where
  vector : Five.Obligations a.loop
  order : a.swapped = false
  cutoff : a.stop = 5
  final : a.final.read true = true

theorem maskExact (f : Lanes) : compactMask false f = pack 64 f := by
  rw [splitPack f 32 32, ← pairExact, ← pairExact]
  simp only [compactMask, Bool.false_eq_true, if_false, pairMask, packedByte, Nat.reduceMul,
    Nat.reduceAdd, Nat.zero_add, ← Nat.add_assoc]

theorem stepExact {a : Plan} (h : Valid a) (x : Input) (ok : Five.Allowed x)
    (i : Nat) (p : Bool) : step a x i p = scan p (marks x i 64) := by
  rw [← Five.stepExact h.vector x ok i p]
  have eq (f : Lanes) : fusedMask 32 f = pack 64 f := by
    simpa only [Nat.zero_add] using fusedPack f 0
  simp only [step, h.order, maskExact, Five.step, eq, Plan.loop,
    Five.Plan.gate, Guard.skip, Bool.false_eq_true, if_false, Five.Plan.all, List.append_nil,
    Probe.eval, List.all_nil, Bool.and_true]
  rfl

/-- Once fewer than five bytes remain there is no further legal start.
    Either the first LF closes the pending line or EOF does. -/
theorem finish (x : Input) (ok : Five.Allowed x) (i k : Nat) (p : Bool)
    (span : i+k = x.n) (last : k < 5) : lines x i p k = p.toNat := by
  induction k generalizing i p with
  | zero => rfl
  | succ k ih =>
    have no : ¬ i+x.w ≤ x.n := by have := ok.width; omega
    have tail := fun q => ih (i+1) q (by omega) (by omega)
    rw [lines]
    split <;> simp [tail, occurs, no]

private theorem tickExact (a : Plan) (x : Input) (ok : Five.Allowed x)
    (i : Nat) (p : Bool) (room : 5 ≤ x.n-i) : tick a x i p = Short.tick x i p := by
  simp only [tick, Short.tick, ok.width, room, if_true]
  split
  · rfl
  split
  · rw [scalarBytes, show List.range 5 = 0 :: List.range' 1 4 by decide, List.all_cons]
    cases e : (x.text i == x.key 0) <;> simp [e]
  · rfl

theorem suffix {a : Plan} (h : Valid a) (x : Input) (ok : Five.Allowed x)
    (k i total : Nat) (p : Bool) (span : i+k = x.n) (acc : total ≤ i) :
    Tail a x i total p (total + lines x i p k) := by
  have len := ok.length
  have width := ok.width
  have stop := h.cutoff
  by_cases room : 5 ≤ x.n-i
  · have next : total + lines x i p k =
        total + (tick a x i p).1 + lines x (i+1) (tick a x i p).2 (k-1) := by
      rw [tickExact a x ok i p room, show k = (k-1)+1 by omega, lines, Short.tick]
      by_cases lf : x.text i = 10
      · simp [lf, Nat.add_assoc]
      · simp [lf,occurs,width,room,show i+5 ≤ x.n by omega,scalarBytes]
    have gain : (tick a x i p).1 ≤ 1 := by
      rw [tickExact a x ok i p room, Short.tick]
      split
      · exact p.toNat_le
      · split <;> exact Nat.zero_le _
    rw [next]
    exact .next (by omega) (by omega) (by intros; constructor <;> omega)
      (by omega) (by omega) (suffix h x ok (k-1) _ _ _ (by omega) (by omega))
  · rw [finish x ok i k p span (by omega), ← congrArg Bool.toNat (keep h.final p)]
    exact .done (by omega) (by omega) (by have := (a.final.read p).toNat_le; omega)
termination_by k
decreasing_by omega

theorem scanExact {a : Plan} (h : Valid a) (x : Input) (ok : Five.Allowed x)
    (k i total : Nat) (p : Bool) (span : i+k = x.n) (acc : total ≤ i) :
    Run a x i total p (total + lines x i p k) := by
  have len := ok.length
  have width := ok.width
  have block : a.limit = 68 := h.vector.block
  by_cases enough : a.limit ≤ x.n-i
  · have reads : Five.Reads a.loop x i := by
      refine ⟨?_,by omega,by change a.limit < 2^64; omega⟩
      intro q mem
      obtain ⟨off, idx⟩ := Probe.bounds h.vector.bounded q mem
      exact ⟨by omega, by intros; omega⟩
    have gain : (step a x i p).1 ≤ 64 := by
      rw [stepExact h x ok]
      exact Nat.le_trans (scanBound _ _) (Nat.le_of_eq (size x i 64))
    have splitAt := cut x i 64 (k-64) p (by omega)
    rw [← stepExact h x ok, Nat.add_sub_of_le (by omega : 64 ≤ k)] at splitAt
    rw [splitAt, ← Nat.add_assoc]
    exact .more (by omega) enough reads (by omega)
      (scanExact h x ok (k-64) _ _ _ (by omega) (by omega))
  · exact .stop (by omega) (by omega) (suffix h x ok k i total p span acc)
termination_by k
decreasing_by omega

theorem certify (plan : Option Plan) (policy : Selector) {scalar neon dense first pair ends router code}
    (adapter : router = bindings)
    (all : ∀ path, Five.Contract scalar neon (implementation dense first pair ends path))
    (source : render plan policy = code) (ready : Ready policy)
    (valid : ∀ a, plan = some a → Valid a) :
    Contract scalar neon dense first pair ends router code := by
  have good (a : Plan) (somePlan : plan = some a) (x : Input) (ok : Five.Allowed x) :
      Run a x 0 0 false (reference x) := by
    simpa only [reference, Nat.zero_add] using
      scanExact (valid a somePlan) x ok x.n 0 0 false (by simp) (by decide)
  refine ⟨adapter,all,plan,policy,source,good,?_⟩
  intro x ok
  obtain ⟨p,runs⟩ := selectTotal policy ready x ok
  refine ⟨p,runs,?_⟩
  have old := anyChoice all p x ok
  cases plan with
  | none => simpa only [Call] using old
  | some a => cases p <;> first | exact old | exact good a rfl x ok

end CLean.Compact
