namespace SPSC
open CLean.Channel

variable {s : Ring UInt64} {r w : Nat} {q : List UInt64}

theorem guards (obs : Observation s r w) :
    (canPush (UInt64.ofNat s.write) (UInt64.ofNat r) ↔ s.write < r + 8) ∧
    (canPop (UInt64.ofNat w) (UInt64.ofNat s.read) ↔ s.read < w) := by
  have a := obs.released_le
  have b := obs.writerWindow
  have c := obs.read_le
  have d := obs.published_le
  exact ⟨push_guard64 (s := s) (cap := 8) (by decide) (by omega) b,
    pop_guard64 (s := s) c (by omega)⟩

theorem indices (i : Nat) :
    (writeSlot (UInt64.ofNat i)).toNat = i % 8 ∧
    (readSlot (UInt64.ofNat i)).toNat = i % 8 := by
  have h := slot64 (cap := 8) (by decide) (by decide) i
  exact ⟨h, h⟩

theorem advance (i : Nat) :
    advanceWrite (UInt64.ofNat i) = UInt64.ofNat (i + 1) ∧
    advanceRead (UInt64.ofNat i) = UInt64.ofNat (i + 1) := by
  rw [UInt64.ofNat_add]
  exact ⟨rfl, rfl⟩

/-- In the model, the selected write cannot overwrite any unread word. -/
theorem acceptedPush (valid : Valid 8 s q) (obs : Observation s r w)
    (admit : canPush (UInt64.ofNat s.write) (UInt64.ofNat r)) (x : UInt64) :
    let index := (writeSlot (UInt64.ofNat s.write)).toNat
    let next := {s with write := s.write + 1, slots := fun j => if j = index then x else s.slots j}
    index < 8 ∧ Valid 8 next (q ++ [x]) ∧
      ∀ i, s.read ≤ i → i < s.write → next.slots (i % 8) = s.slots (i % 8) := by
  obtain ⟨_, bound, frame, queue⟩ :=
    push_safe valid obs.released_le ((guards obs).1.mp admit) x
  dsimp only
  rw [(indices s.write).1]
  exact ⟨bound, queue, frame⟩

theorem acceptedPop (valid : Valid 8 s q) (obs : Observation s r w)
    (admit : canPop (UInt64.ofNat w) (UInt64.ofNat s.read)) :
    let index := (readSlot (UInt64.ofNat s.read)).toNat
    index < 8 ∧ ∃ tail, q = s.slots index :: tail ∧ Valid 8 {s with read := s.read + 1} tail := by
  dsimp only
  rw [(indices s.read).2]
  exact pop_safe valid obs.published_le ((guards obs).2.mp admit)

theorem distinctSlots (obs : Observation s r w)
    (push : canPush (UInt64.ofNat s.write) (UInt64.ofNat r))
    (pop : canPop (UInt64.ofNat w) (UInt64.ofNat s.read)) :
    (readSlot (UInt64.ofNat s.read)).toNat ≠ (writeSlot (UInt64.ofNat s.write)).toNat := by
  rw [(indices s.read).2, (indices s.write).1]
  exact (disjoint (s := s) (cap := 8) obs.released_le obs.published_le
    ⟨Nat.le_refl _, (guards obs).2.mp pop⟩ ⟨Nat.le_refl _, (guards obs).1.mp push⟩).2.2

end SPSC
