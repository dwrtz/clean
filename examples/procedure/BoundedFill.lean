import Bounds
import Fill

namespace BoundedFill
open CLean.Proc

/-- A caller clamps its request to the live allocation using a separate
    checked C unit. The reverse fill then touches exactly those cells. -/
theorem fills_prefix (s : State) (request cap : UInt64)
    (live : cap.toNat ≤ s.size "data") :
    let n := Bounds.cl_min request cap
    let start := s.set "left" n
    ∃ t, Runs Fill.Translation.program Fill.cl_fill start t ∧
      Fill.remaining t = 0 ∧ n ≤ request ∧
      ∀ x j, t.cell x j =
        if x = "data" ∧ j < n.toNat then s.word "value" else s.cell x j := by
  have h := Bounds.cl_min_spec request cap
  let t := s.set "left" (Bounds.cl_min request cap)
  have valid : Fill.admissible t := Nat.le_trans (UInt64.le_iff_toNat_le.mp h.2.1) live
  obtain ⟨u,run,inv,zero⟩ := Fill.cl_fill_spec t valid
  refine ⟨u,run,zero,h.1,?_⟩
  intro x j
  unfold Fill.remaining at zero
  simpa [zero,t,Fill.remaining,State.set] using inv.2.2.2 x j

end BoundedFill
