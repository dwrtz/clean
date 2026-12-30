import Init

namespace CLean.Access

/-- In a byte-file model a reader observes blocks of a fixed-size input.
    The answer can depend on the contents of the blocks it observes and
    on fixed metadata such as size. This permits adaptive reads. -/
def Observes {Block : Type} (read : (Nat → Block) → List Nat)
    (answer : (Nat → Block) → Nat) : Prop :=
  ∀ x y, (∀ i ∈ read x, x i = y i) → answer x = answer y

/-- Replacing a span within one previously nonmatching row, with no
    change in row boundaries, adds exactly one matching row. -/
theorem added {Row : Type} (hit : Row → Bool) (pre post : List Row)
    (old new : Row) (miss : hit old = false) (found : hit new = true) :
    ((pre ++ new :: post).filter hit).length =
      ((pre ++ old :: post).filter hit).length + 1 := by
  simp [List.filter_append, miss, found, Nat.add_assoc]

/-- If changing only one block can change the answer, the reader has
    to observe that block on the original input. -/
theorem necessary {Block : Type} (read : (Nat → Block) → List Nat)
    (answer : (Nat → Block) → Nat) (ok : Observes read answer)
    (x y : Nat → Block) (block : Nat)
    (same : ∀ i, i ≠ block → x i = y i) (changed : answer x ≠ answer y) :
    block ∈ read x := by
  apply Classical.byContradiction
  intro skip
  apply changed
  apply ok
  intro i seen
  exact same i (fun eq => skip (eq ▸ seen))

theorem distinct (blocks observations : List Nat) (unique : blocks.Nodup)
    (sub : blocks ⊆ observations) : blocks.length ≤ observations.length := by
  induction blocks generalizing observations with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have seen : a ∈ observations := sub (by simp)
    have keep : rest ⊆ observations.erase a := by
      intro k hk
      have neq : k ≠ a := fun eq => fresh (eq ▸ hk)
      exact (List.mem_erase_of_ne neq).mpr (sub (by simp [hk]))
    have h := ih (observations.erase a) tail keep
    have e := List.length_erase_of_mem seen
    have pos : 0 < observations.length := by
      cases observations <;> simp_all
    simp only [List.length_cons]
    omega

/-- A list of distinct witness blocks lower-bounds block observations.
    This says nothing about DRAM transactions or elapsed time. -/
theorem lower {Block : Type} (read : (Nat → Block) → List Nat)
    (answer : (Nat → Block) → Nat) (ok : Observes read answer)
    (x : Nat → Block) (blocks : List Nat) (unique : blocks.Nodup)
    (witness : ∀ k ∈ blocks, ∃ y, (∀ i, i ≠ k → x i = y i) ∧ answer x ≠ answer y) :
    blocks.length ≤ (read x).length := by
  apply distinct blocks (read x) unique
  intro k hk
  obtain ⟨y, same, changed⟩ := witness k hk
  exact necessary read answer ok x y k same changed

end CLean.Access
