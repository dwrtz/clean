
namespace CLean.Queries

/- Untrusted plan witness. CLean checks the exact type in a separate
   environment. Neither the template expander nor this file chooses it. -/
theorem verified : Contract queryG queryJ := by
  let p : Plan := ⟨64, 64, .first, .last, true, true, true, true, 4, false, 4, 95, true, true⟩
  have ok : Safe p := by
    constructor
    · first | decide +kernel | fail "64 legal starts required before a vector load"
    · first | decide +kernel | fail "skip must advance exactly one window"
    · first | decide +kernel | fail "the mandatory probe cannot be discarded"
    · first | decide +kernel | fail "right literal must start after the left literal"
    · first | decide +kernel | fail "batch size outside stack bound"
    · first | decide +kernel | fail "NEON lane spacing must be four bits"
    · first | decide +kernel | fail "invalid bytes must stop string scanning"
    · first | decide +kernel | fail "selection must include the threshold"
    · first | decide +kernel | fail "rejected rows cannot emit"
  refine ⟨p, ?_, ?_, ok, certify p ok⟩
  · first | decide +kernel | fail "unsupported grep body"
  · first | decide +kernel | fail "unsupported JSON body"

end CLean.Queries
