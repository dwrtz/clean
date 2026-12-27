import Std

namespace Vec

abbrev Word := Fin 4294967296
def maxCap : Nat := 4611686018427387903

/- Both loops extend a contiguous initialized prefix. Each body reads a value,
   checks that the destination index is the next free slot in the block, writes
   one word, then advances a size_t index. The list models logical contents
   rather than the uninitialized remainder of the backing allocation.

   A missing source word, a gap, an out-of-bounds write, a wrapping increment
   or exhaustion of the iteration budget yields none. At exit we expose just
   the requested prefix. Shrinking never reads the discarded suffix. -/
def writeLoop (read : Nat → Option Word) (step target cap : Nat) :
    Nat → Nat → List Word → Option (List Word)
  | 0, _, _ => none
  | fuel+1, i, written =>
    if i < target then
      if i = written.length ∧ i < cap ∧ i + step ≤ 18446744073709551615 then
        match read i with
        | none => none
        | some w => writeLoop read step target cap fuel (i+step) (written ++ [w])
      else none
    else if target ≤ written.length then some (written.take target) else none

def copy (step : Nat) (xs : List Word) (cap : Nat) : Option (List Word) :=
  writeLoop (fun j => xs[j]?) step xs.length cap (xs.length+1) 0 []

def fill (step : Nat) (xs : List Word) (k : Nat) (val : Word) (cap : Nat) :
    Option (List Word) :=
  if xs.length ≤ cap then
    writeLoop (fun _ => some val) step k cap (k-xs.length+1) xs.length xs
  else none

def resized (xs : List Word) (k : Nat) (val : Word) : List Word :=
  xs.take k ++ List.replicate (k-xs.length) val

theorem resized_length (xs : List Word) (k : Nat) (val : Word) :
    (resized xs k val).length = k := by
  simp only [resized, List.length_append, List.length_take, List.length_replicate]
  omega

-- Propose a relation I(index, target, capacity). It must hold on entry
-- for both copy and fill, preserve itself, and justify every destination
-- access and the index increment on a taken edge. The proof generator
-- supplies this witness without changing the statement of API.
def SafeInvariant (I : Nat → Nat → Nat → Prop) : Prop :=
  (∀ i k cap, i ≤ k → k ≤ cap → cap ≤ maxCap → I i k cap) ∧
  (∀ i k cap, I i k cap → i < k →
    i < cap ∧ i + 1 ≤ 18446744073709551615 ∧ I (i+1) k cap)

def HasCopyInvariant : Prop := ∃ I, SafeInvariant I

-- The data invariant is written = ys.take i. The reader need only be defined for
-- the part still to be written, so the same argument handles both loop bodies.
theorem writeLoop_ok (inv : HasCopyInvariant) (read : Nat → Option Word) (ys : List Word) (k cap : Nat)
    (hk : ys.length = k) (hc : k ≤ cap) (hb : cap ≤ maxCap)
    (fuel i : Nat) (hi : i ≤ k) (hf : k-i < fuel)
    (hr : ∀ j, i ≤ j → j < k → read j = ys[j]?) :
    writeLoop read 1 k cap fuel i (ys.take i) = some ys := by
  obtain ⟨I, entry, edge⟩ := inv
  have bound : I i k cap := entry i k cap hi hc hb
  clear entry hc hb
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [writeLoop]
    by_cases h : i < k
    · have inRange : i < ys.length := by omega
      obtain ⟨inside, representable, next⟩ := edge i k cap bound h
      have room : i = (ys.take i).length ∧ i < cap ∧ i+1 ≤ 18446744073709551615 := by
        refine ⟨?_, inside, representable⟩
        rw [List.length_take]
        omega
      rw [if_pos h, if_pos room, hr i (by omega) h, List.getElem?_eq_getElem inRange]
      simp only [List.take_append_getElem inRange]
      exact ih (i+1) (by omega) (by omega) (fun j hj hj' => hr j (by omega) hj') next
    · have eq : i = k := by omega
      rw [if_neg h, eq, List.take_of_length_le (show ys.length ≤ k by omega)]
      rw [if_pos (show k ≤ ys.length by omega), List.take_of_length_le (show ys.length ≤ k by omega)]

theorem copy_ok (inv : HasCopyInvariant) (xs : List Word) (cap : Nat) (a : xs.length ≤ cap) (b : cap ≤ maxCap) :
    copy 1 xs cap = some xs := by
  simpa [copy] using writeLoop_ok inv (fun j => xs[j]?) xs xs.length cap rfl a b
    (xs.length+1) 0 (by omega) (by omega) (fun _ _ _ => rfl)

theorem fill_ok (inv : HasCopyInvariant) (xs : List Word) (k : Nat) (val : Word) (cap : Nat)
    (a : xs.length ≤ cap) (b : k ≤ cap) (c : cap ≤ maxCap) :
    fill 1 xs k val cap = some (resized xs k val) := by
  rw [fill, if_pos a]
  by_cases hk : xs.length ≤ k
  · have hr : ∀ j, xs.length ≤ j → j < k → some val = (resized xs k val)[j]? := by
      intro j hj hj'
      rw [resized, List.take_of_length_le hk, List.getElem?_append_right hj,
        List.getElem?_replicate, if_pos (show j-xs.length < k-xs.length by omega)]
    have prefixEq : (resized xs k val).take xs.length = xs := by
      rw [resized, List.take_of_length_le hk]
      simp
    have ok := writeLoop_ok inv (fun _ => some val) (resized xs k val) k cap
      (resized_length xs k val) b c (k-xs.length+1) xs.length hk (by omega) hr
    rw [prefixEq] at ok
    exact ok
  · have hle : k ≤ xs.length := by omega
    have d : k - xs.length = 0 := by omega
    simp [writeLoop, resized, d, hle]

end Vec
