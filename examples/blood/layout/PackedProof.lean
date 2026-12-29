
namespace CLean.Packed
open Simd Short

theorem maskExact (choice : Bool) (f : Lanes) : mask choice f = fusedMask 32 f := by
  cases choice
  · rfl
  · change Compact.compactMask false f = _
    rw [Compact.maskExact]
    simpa only [Nat.zero_add] using (fusedPack f 0).symm

theorem stepExact (a : Plan) (x : Input) (i : Nat) (p : Bool) :
    step a x i p = block a.loop x i p := by
  simp only [step, maskExact]
  rfl

theorem transfer {a : Plan} {x i t p r} (h : Short.Loop a.loop x i t p r) :
    Loop a x i t p r := by
  induction h with
  | stop hi endOfBlocks tail => exact .stop hi endOfBlocks tail
  | more hi room reads safe _ ih =>
    apply Loop.more hi room reads <;> rw [stepExact] <;> assumption

theorem certify (a : Option Plan) (c : Compact.Plan) (s : Adaptive.Selector)
    {scalar neon compact code : String} (tail : Five.helpers.scalar = scalar)
    (vector : Five.helpers.vector = neon) (source : Compact.render (some c) s = compact)
    (order : c.swapped = false) (parsed : render a = code)
    (valid : ∀ b, a = some b → b.displacement = 0 ∧ b.incoming = .pending) :
    Contract scalar neon compact code := by
  refine ⟨tail, vector, ⟨c, s, source, order⟩, a, parsed, ?_⟩
  intro x ok
  have h : Short.Obligations Five.helpers := by constructor <;> decide +kernel
  have run := Short.scanExact h x ok x.n 0 0 false (by simp) (by decide)
  have width : Five.helpers.isa.width x.w = x.w := by
    have := ok.width
    simp only [Five.helpers, ISA.width]
    repeat' first | omega | split
  have old : Short.Run Five.helpers x 0 0 false (reference x) := by
    rw [Short.Run, width]
    simpa only [reference, Nat.zero_add] using run
  cases a with
  | none => exact old
  | some b =>
    obtain ⟨d, c⟩ := valid b rfl
    have same : b.loop = Five.helpers := by simp [Plan.loop, d, c, Five.helpers]
    apply transfer
    rw [same]
    exact old

end CLean.Packed
