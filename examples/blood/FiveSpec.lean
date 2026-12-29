import ShortSpec

namespace CLean.Five
open Short

/-- A separate domain for exactly five bytes. The LF/EOF reference
    and the two immutable exact-length spans are shared with Short. -/
structure Allowed (x : Input) : Prop where
  length : x.n < 2^63
  width : x.w = 5
  literal : ∀ j < x.w, x.key j ≠ 10 ∧ 0 < x.key j ∧ x.key j < 128

theorem inhabited : ∃ x, Allowed x :=
  ⟨⟨fun _ => 0,0,fun _ => 97,5⟩,by constructor <;> decide +kernel⟩

end CLean.Five
