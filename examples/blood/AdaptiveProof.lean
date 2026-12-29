import AdaptiveSource

namespace CLean.Adaptive
open Simd Short

/-- The mathematical population count of a 64-bit word cannot exceed 64. -/
private theorem countBound (v k : Nat) : ones v k ≤ k := by
  induction k generalizing v with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones]
    have := ih (v / 2)
    omega

theorem gainBound (f : Lanes) : gain f ≤ 64 := countBound _ _

structure Valid (s : Prefix) : Prop where
  blocks : s.limit % 64 = 0
  span : s.limit + s.offset ≤ s.guard
  offset : s.offset < 5
  index : s.index < 5
  same : s.offset = s.index
  guard : s.guard < 2^63
  thresholds : s.rules.all (fun r => decide (r.minimum < 2^63))

theorem constants {s} (h : Valid s) : literals s := by
  have := h.guard
  have := h.span
  have := h.index
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h.thresholds r hr)

/-- The prefix scan consumes whole vectors. Both accumulators are bounded
    by the number of starts already sampled. -/
theorem sampleExact {s} (h : Valid s) (x : Input) (ok : Five.Allowed x)
    (enough : s.guard ≤ x.n) (blocks i a b : Nat)
    (span : i+64*blocks = s.limit) (ha : a ≤ i) (hb : b ≤ i) :
    ∃ u v, Sample s x i a b u v ∧ u ≤ s.limit ∧ v ≤ s.limit := by
  have len := ok.length
  have width := ok.width
  have endLoad := h.span
  have key := h.index
  induction blocks generalizing i a b with
  | zero => exact ⟨a,b,.stop (by omega),by omega,by omega⟩
  | succ blocks ih =>
    have left : i+64 ≤ s.limit := by omega
    have reads : Reads s x i :=
      ⟨⟨by omega,by omega⟩,by intro k hk; constructor <;> omega,by omega⟩
    have single := gainBound (firstLane x i)
    have double := gainBound (pairLane s x i)
    obtain ⟨u,v,run,hu,hv⟩ := ih (i+64) (a+gain (firstLane x i))
      (b+gain (pairLane s x i)) (by omega) (by omega) (by omega)
    exact ⟨u,v,.more (by omega) reads (by omega) (by omega) run,hu,hv⟩

def Ready (policy : Selector) : Prop :=
  match policy.sample with
  | none => True
  | some s => Valid s

theorem selectTotal (policy : Selector) (h : Ready policy) (x : Input)
    (ok : Five.Allowed x) : ∃ path, Select x policy path := by
  obtain ⟨_|s,p⟩ := policy
  · exact ⟨p,.direct⟩
  change Valid s at h
  by_cases short : x.n < s.guard
  · exact ⟨_,.small (constants h) short⟩
  have enough : s.guard ≤ x.n := by omega
  have blocks := h.blocks
  obtain ⟨u,v,run,_,_⟩ := sampleExact h x ok enough (s.limit/64) 0 0 0
    (by omega) (by decide) (by decide)
  exact ⟨_,.measured (constants h) enough run⟩

/-- Even an adversarial choice gives the same answer. The sampler's
    estimates are never used as a partial count or a starting offset. -/
theorem anyChoice {scalar neon dense first pair ends}
    (all : ∀ path, Five.Contract scalar neon (implementation dense first pair ends path))
    (path : Path) (x : Input) (ok : Five.Allowed x) :
    ∃ plan : Five.Plan, plan.render = implementation dense first pair ends path ∧
      Five.Run plan x 0 0 false (reference x) := by
  obtain ⟨_,_,plan,render,correct⟩ := all path
  exact ⟨plan,render,(correct x ok).2⟩

theorem certify (policy : Selector) {scalar neon dense first pair ends router code}
    (adapter : router = bindings)
    (all : ∀ path, Five.Contract scalar neon (implementation dense first pair ends path))
    (source : policy.render = code) (valid : Ready policy) :
    Contract scalar neon dense first pair ends router code := by
  refine ⟨adapter,all,policy,source,?_⟩
  intro x ok
  obtain ⟨p,runs⟩ := selectTotal policy valid x ok
  exact ⟨p,runs,anyChoice all p x ok⟩

end CLean.Adaptive
