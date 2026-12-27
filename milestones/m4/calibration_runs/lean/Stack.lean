
namespace Vec

theorem append_safe (s : State) (h : Valid s) (x : Word) (free : s.len < s.cap) :
    appendRun s x = some (yes (appended s x)) ∧ Valid (appended s x) := by
  have bound := h.bytes
  unfold maxCap at bound
  have own := hasOwner s h (by omega)
  have width : s.len + 1 ≤ 18446744073709551615 := by omega
  rw [appendRun, if_pos ⟨free,own,width⟩]
  refine ⟨rfl, ?_⟩
  exact ⟨by simp [appended, h.initialized], Nat.succ_le_of_lt free, h.bytes, h.shape,
         h.ownership, h.age, h.ledger⟩

theorem grow_bounds (c : Nat) (h : c ≤ maxCap/2) :
    c < growth c ∧ growth c ≤ maxCap ∧ growth c ≤ 18446744073709551615 := by
  unfold growth
  unfold maxCap at *
  split <;> omega

theorem push_correct (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (x : Word) (g : Bool) :
    push (policy mode) s x g = some (pushSpec s x g) ∧ Sound s (pushSpec s x g) := by
  have space := h.space
  rw [push, if_neg (by simp [policy] : ¬ (policy mode).refuse = true), pushSpec]
  by_cases full : s.len = s.cap
  · rw [if_pos full, if_neg (show ¬s.len < s.cap by omega)]
    by_cases big : s.cap > maxCap / 2
    · rw [if_pos big, if_neg (show ¬(2*s.cap ≤ maxCap ∧ g = true) by omega)]
      exact ⟨rfl, h, fun _ => rfl⟩
    rw [if_neg big]
    have small : s.cap ≤ maxCap/2 := by omega
    have twice : 2*s.cap ≤ maxCap := by omega
    rcases grow_bounds s.cap small with ⟨more, fits, rep⟩
    have mul : (if s.cap = 0 then (policy mode).initial else s.cap * (policy mode).factor) = growth s.cap := by
      simp [growth, policy, Nat.mul_comm]
    simp only [mul, if_pos rep, reserve_correct mode inv s h]
    have newCap : ¬growth s.cap ≤ s.cap := by omega
    have valid := valid_move s h (growth s.cap) more fits
    have room : (move s (growth s.cap)).len < (move s (growth s.cap)).cap :=
      Nat.lt_of_le_of_lt space more
    rcases append_safe _ valid x room with ⟨append, kept⟩
    cases g with
    | false => simp [reserveSpec, newCap, no, h, Sound]
    | true =>
      simp only [reserveSpec, if_neg newCap, fits, twice, and_self, ↓reduceIte]
      exact ⟨append, kept, by simp [yes]⟩
  · have room : s.len < s.cap := by omega
    rw [if_neg full, if_pos room]
    rcases append_safe s h x room with ⟨append, kept⟩
    exact ⟨append, kept, by simp [yes]⟩

theorem pop_correct (mode : Nat) (s : State) (h : Valid s) :
    pop (policy mode) s = some (popSpec s) ∧ Sound s (popSpec s) := by
  have size := h.initialized
  have room := h.space
  by_cases empty : s.len = 0
  · have nil : s.xs = [] := List.eq_nil_of_length_eq_zero (size.trans empty)
    simp [pop, popSpec, nil, empty, policy, Sound, no, h]
  have ne : s.xs ≠ [] := by
    intro bad
    rw [bad, List.length_nil] at size
    omega
  have read := List.getElem?_eq_getElem (show s.len - 1 < s.xs.length by omega)
  have live := hasOwner s h (by omega)
  have inside : s.len - 1 < s.cap := by omega
  rw [pop, popSpec, if_neg empty, if_neg (show ¬s.xs.isEmpty = true by simp [ne])]
  simp only [if_pos (And.intro inside live), read]
  constructor
  · simp only [List.dropLast_eq_take, List.getLast?_eq_getElem?, size, read]
  · exact ⟨⟨by simp [size], by dsimp; omega, h.bytes, h.shape,
      h.ownership, h.age, h.ledger⟩, by simp⟩

-- The result of a successful pop is the last element, and putting it back
-- onto the shortened prefix recovers the exact pre-state sequence.
theorem pop_lifo (mode : Nat) (s : State) (h : Valid s) (x : Word) (xs : List Word)
    (last : s.xs = xs ++ [x]) :
    ∃ t, pop (policy mode) s = some ⟨t,true,some x⟩ ∧ t.xs = xs ∧ t.cap = s.cap ∧ t.ptr = s.ptr := by
  rw [(pop_correct mode s h).1, popSpec]
  have ne : s.xs ≠ [] := by simp [last]
  have hx := List.getLast?_eq_some_iff.mpr (show ∃ ys, s.xs = ys ++ [x] from ⟨xs,last⟩)
  rw [if_neg (show ¬s.xs.isEmpty = true by simp [ne]), hx]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp [List.dropLast_eq_take, last]

end Vec
