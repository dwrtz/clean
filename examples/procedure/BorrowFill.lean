import Borrow
import Fill

open CLean.Proc CLean.Region CLean.Borrow

theorem fillBorrow {b : Block UInt64} {a : Handle} (live : owns b a)
    (s : State) (ready : (s.word "left").toNat ≤ a.hi - a.lo) :
    ∃ b', Effect a b b' ∧ ∀ j, j < (s.word "left").toNat →
      CLean.Region.read b' a j = some (s.word "value") := by
  have m := projected live "data" s
  have ok : Fill.admissible (view live "data" s) := by
    unfold Fill.admissible
    rw [m.size]
    exact ready
  obtain ⟨u,b',_,⟨inv,zero⟩,after,effect⟩ := m.total Fill.cl_fill_spec ok
  refine ⟨b',effect,?_⟩
  intro j hj
  have below : j < u.size "data" := by rw [after.size]; omega
  rw [after.cell j below, inv.2.2.2 "data" j]
  have index : j < Fill.remaining (view live "data" s) := hj
  rw [if_pos ⟨rfl, zero ▸ Nat.zero_le j,index⟩]
  rfl
