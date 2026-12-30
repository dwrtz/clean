import Count
namespace CLean.Count

/-- Consecutive 4 KiB boundary windows are disjoint. A boundary
    chosen immediately after LF is strictly before the next window's
    first possible cut, and strictly inside the mapping. -/
theorem window (pos step delta n : Nat) (wide : 4096 < step)
    (within : delta < 4096) (room : pos + step ≤ n) :
    pos < pos + delta + 1 ∧ pos + delta + 1 < pos + step ∧ pos + delta + 1 < n :=
  by omega

/-- Once a partition has been made at line boundaries, summing
    per-region counts counts exactly the matching rows, even when a
    proposed cut was dropped because the line was too long. -/
theorem regions {α : Type} (hit : α → Bool) (chunks : List (List α)) :
    (chunks.flatten.filter hit).length =
      (chunks.map fun rows => (rows.filter hit).length).sum := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih =>
    rw [List.flatten_cons, List.filter_append, List.length_append, ih,
        List.map_cons, List.sum_cons]

/-- Every interleaved region contributes at least the common prefix of
    legal starts. Its shifted loads fit, and the two-group lookahead
    is valid when enabled. The remaining starts form exactly the tail. -/
theorem interleave (len width common pos lane shift : Nat)
    (positive : 0 < width) (fits : width ≤ len)
    (shortest : common ≤ len - width + 1) (group : pos + 256 ≤ common)
    (index : lane < 256) (within : shift < width) :
    pos + lane + shift < len ∧ pos + lane + width ≤ len ∧
    (pos + 256 + 512 ≤ common → pos + lane + 512 < len) ∧
    pos + 256 + (len - (pos + 256) + 1 - width) = len - width + 1 := by omega

/-- Rotating between two regions cannot mix their pending line flags.
    Completing each region with its own flag gives the serial total. -/
theorem rotate (a b c d : List Mark) :
    (scan false (a ++ c)).1 + (scan false (b ++ d)).1 =
      (scan false a).1 + (scan false b).1 +
      (scan (scan false a).2 c).1 + (scan (scan false b).2 d).1 := by
  rw [append, append]
  omega

/-- In the two-word literal check, both loads stay in the candidate
    and their union covers every byte, even for overlapping words. -/
theorem words (start len word stop : Nat)
    (fits : start + len ≤ stop) (lower : word ≤ len) (upper : len ≤ 2 * word) :
    start + word ≤ stop ∧ start ≤ start + len - word ∧
    start + len - word + word ≤ stop ∧
    ∀ i, i < len → i < word ∨ len - word ≤ i := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i hi
  omega

/-- Agreement of the prefix and suffix implies agreement of all lanes.
    The native implementation uses memcpy to read unaligned words. -/
theorem covered (input literal : Nat → UInt8) (len word : Nat)
    (lower : word ≤ len) (upper : len ≤ 2 * word)
    (front : ∀ i, i < word → input i = literal i)
    (suffix : ∀ i, i < word → input (len-word+i) = literal (len-word+i)) :
    ∀ i, i < len → input i = literal i := by
  intro i hi
  by_cases early : i < word
  · exact front i early
  · have h := suffix (i-(len-word)) (by omega)
    rwa [show len-word+(i-(len-word)) = i by omega] at h

/-- A tile ends either just after LF or at EOF. In the LF case, the
    search span is in range and the remaining input strictly shrinks. -/
theorem tile (n size delta : Nat) (within : size < n) (lf : delta < n - size) :
    0 < size + delta + 1 ∧ size + delta + 1 ≤ n ∧
    n - (size + delta + 1) < n := by omega

/-- The ordered list of independent results, including repeated queries
    and zero counts, is unchanged by splitting into complete-line tiles. -/
theorem grouped {α : Type} (queries : List (α → Bool)) (tiles : List (List α)) :
    (queries.map fun hit => (tiles.flatten.filter hit).length) =
    queries.map fun hit => (tiles.map fun rows => (rows.filter hit).length).sum := by
  simp only [regions]

/-- A compacted entry preserves the block's original offset and lane mask. -/
abbrev ProbeBlock := Nat × UInt64

def retained (blocks : List ProbeBlock) : List ProbeBlock :=
  blocks.filter fun b => b.2 != 0

/-- The next store is unconditional, even when its mask is zero. At most
    one entry per previously processed group of 64 starts is live. -/
theorem compactSlot (seen : List ProbeBlock) (live : 64 * seen.length < 16384) :
    (retained seen).length < 256 := by
  have bound : (retained seen).length ≤ seen.length := List.length_filter_le _ _
  omega

/-- Both vector loads fit, including a shift by the filter offset. The
    optional 8 KiB lookahead still prefetches a legal start in the input. -/
theorem compactLoads (bytes left width offset blockIndex lane : Nat)
    (legal : left ≤ bytes - width + 1) (full : 16384 ≤ left)
    (shift : offset < width) (live : blockIndex < 256) (index : lane < 64) :
    let k := 64 * blockIndex
    let ahead := if 16384 + 8192 ≤ left then 8192 else 0
    k + lane < bytes ∧ k + lane + offset < bytes ∧ k + lane + width ≤ bytes ∧
    ahead + k < left ∧ ahead + k < bytes := by
  dsimp
  split <;> omega

/-- Writing at count and advancing only for a nonzero mask extends the
    ordered live prefix. The unused part of the buffer is arbitrary. -/
theorem compactWrite (seen buf : List ProbeBlock) (b : ProbeBlock) (count : Nat)
    (size : buf.length = 256) (live : 64 * seen.length < 16384)
    (used : count = (retained seen).length) (ordered : buf.take count = retained seen) :
    let next := count + (b.2 != 0).toNat
    next = (retained (seen ++ [b])).length ∧
    (buf.set count b).take next = retained (seen ++ [b]) := by
  have slot := compactSlot seen live
  have room : count < (buf.set count b).length := by rw [List.length_set]; omega
  have prior : (buf.set count b).take count = retained seen := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; omega), ordered]
  have more : (buf.set count b).take (count+1) = retained seen ++ [b] := by
    rw [List.take_succ_eq_append_getElem room, prior, List.getElem_set_self]
  subst count
  unfold retained at *
  by_cases h : b.2 = 0
  · simp [h, prior]
  · have keep : (b.2 != 0) = true := by simp [h]
    simp [keep, more]

/-- An empty mask makes no calls to the candidate visitor. All other
    blocks reach the same visitor in order, with its entire state intact. -/
theorem compactVisit {α : Type} (visit : α → ProbeBlock → α)
    (empty : ∀ s k, visit s (k, 0) = s) (blocks : List ProbeBlock) (state : α) :
    (retained blocks).foldl visit state = blocks.foldl visit state := by
  induction blocks generalizing state with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨k,hits⟩ := b
    unfold retained at *
    by_cases h : hits = 0
    · subst hits; simp [empty, ih]
    · simp [h, ih]

/-- Tile boundaries do not reset the count or the current line. This
    equality holds for any incoming state and hence also before a tail. -/
theorem compactTiles {α : Type} (visit : α → ProbeBlock → α)
    (empty : ∀ s k, visit s (k, 0) = s) (tiles : List (List ProbeBlock)) (state : α) :
    tiles.foldl (fun s xs => (retained xs).foldl visit s) state =
      tiles.flatten.foldl visit state := by
  induction tiles generalizing state with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.foldl_cons, compactVisit visit empty, ih, List.flatten_cons, List.foldl_append]

/-- Each 512-start group for an exact three-byte literal uses eight
    windows. The optional prefetch is also within the remaining input. -/
theorem tripleLoads (bytes left group lane : Nat)
    (legal : left + 2 ≤ bytes) (full : 512 ≤ left)
    (vector : group < 8) (live : lane < 64) :
    64*group + lane + 2 < bytes ∧
    (8192 + 512 ≤ left → 64*group + 8192 < left) := by omega

end CLean.Count
