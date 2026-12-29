import Init

/- Short literals cannot contain LF. Each legal start therefore has just
   one of three states. At bit i, hit means that a full match starts there.
   An LF ends the current line. Bits are encoded least significant first. -/
namespace CLean.Count

inductive Mark | other | hit | lf deriving DecidableEq

def mask (which : Mark) : List Mark → Nat
  | [] => 0
  | m :: ms => (if m = which then 1 else 0) + 2 * mask which ms

/-- Scalar reference, returning the number of closed matching lines
    and whether there is a match on the still-open line. -/
def scan (pending : Bool) : List Mark → Nat × Bool
  | [] => (0, pending)
  | .other :: ms => scan pending ms
  | .hit :: ms => scan true ms
  | .lf :: ms => ((scan false ms).1 + pending.toNat, (scan false ms).2)

/-- Count the set bits of LF & ~difference, one bit at a time. -/
def cleared : List Mark → Nat → Nat
  | [], _ => 0
  | m :: ms, d => cleared ms (d / 2) + (if m = .lf ∧ d % 2 = 0 then 1 else 0)

/-- Subtract-with-borrow returns a width-bounded difference d and an
    outgoing borrow b. Its arithmetic specification is the second premise.
    For any width, this yields exactly the scalar count and pending flag. -/
theorem block (xs : List Mark) (p b : Bool) (d : Nat)
    (small : d < 2^xs.length)
    (sub : d + mask .hit xs + p.toNat = mask .lf xs + 2^xs.length * b.toNat) :
    scan p xs = (cleared xs d, b) := by
  induction xs generalizing p d with
  | nil =>
    cases p <;> cases b <;> simp [mask, scan, cleared] at * <;> omega
  | cons m ms ih =>
    simp only [List.length_cons, Nat.pow_succ] at small sub
    rw [Nat.mul_right_comm (2^ms.length) 2 b.toNat] at sub
    have bound : d/2 < 2^ms.length := by omega
    cases m with
    | other =>
      simp [mask] at sub
      have h := ih p (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      simp [scan, cleared, h]
    | hit =>
      simp [mask] at sub
      have h := ih true (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      simp [scan, cleared, h]
    | lf =>
      simp [mask] at sub
      have h := ih false (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      have k : p.toNat = (if d % 2 = 0 then 1 else 0) := by
        cases p <;> simp at sub ⊢ <;> omega
      simp [scan, cleared, h, k]

private theorem maskBound (m : Mark) (xs : List Mark) : mask m xs < 2^xs.length := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Instantiation for an entire 64-bit word. The difference is reduced
    modulo 2^64. The borrow comparison uses the unbounded sum, including
    the otherwise overflowing case of all hits plus an incoming borrow. -/
theorem word (xs : List Mark) (len : xs.length = 64) (p : Bool) :
    let nl := mask .lf xs
    let subtrahend := mask .hit xs + p.toNat
    let d := UInt64.ofNat (nl + 2^64 - subtrahend)
    scan p xs = (cleared xs d.toNat, decide (nl < subtrahend)) := by
  dsimp
  have hn := maskBound .lf xs
  have hh := maskBound .hit xs
  rw [len] at hn hh
  apply block
  · rw [len]; exact UInt64.toNat_lt _
  · rw [len, UInt64.toNat_ofNat']
    by_cases h : mask .lf xs < mask .hit xs + p.toNat
    · simp only [h, decide_true, Bool.toNat_true]
      cases p <;> simp at * <;> omega
    · simp only [h, decide_false, Bool.toNat_false]
      cases p <;> simp at * <;> omega

/-- The outgoing borrow can initialize the next block. -/
theorem append (xs ys : List Mark) (p : Bool) :
    scan p (xs ++ ys) = ((scan p xs).1 + (scan (scan p xs).2 ys).1,
                            (scan (scan p xs).2 ys).2) := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons m ms ih =>
    cases m <;> simp [scan, ih, Nat.add_assoc, Nat.add_comm]

/-- The two 64-start groups and both prefetch addresses fit. -/
theorem pair (n pos width distance shift lane : Nat)
    (live : pos + distance + 128 ≤ n - width + 1)
    (offset : shift < width) (index : lane < 128) :
    pos + distance < n ∧ pos + distance + 64 < n ∧
    pos + lane + shift < n ∧ pos + lane + width ≤ n := by omega

/-- A hit marks the final byte of the left piece. The pending bit
    before each lane determines whether a right piece can start there. -/
def ready (p : Bool) : List Mark → List Bool
  | [] => []
  | .other :: xs => p :: ready p xs
  | .hit :: xs => p :: ready true xs
  | .lf :: xs => p :: ready false xs

/-- XOR of the line-end, left-end and subtraction result bits. -/
def incoming : List Mark → Nat → List Bool
  | [], _ => []
  | m :: ms, d =>
    (decide (m = .lf) ^^ decide (m = .hit) ^^ decide (d % 2 = 1)) :: incoming ms (d/2)

theorem eligible (xs : List Mark) (p b : Bool) (d : Nat)
    (small : d < 2^xs.length)
    (sub : d + mask .hit xs + p.toNat = mask .lf xs + 2^xs.length * b.toNat) :
    incoming xs d = ready p xs := by
  induction xs generalizing p d with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.length_cons, Nat.pow_succ] at small sub
    rw [Nat.mul_right_comm (2^ms.length) 2 b.toNat] at sub
    have bound : d/2 < 2^ms.length := by omega
    cases m with
    | other =>
      simp [mask] at sub
      have h := ih p (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      cases p <;> simp [incoming, ready, h] at sub ⊢ <;> omega
    | hit =>
      simp [mask] at sub
      have h := ih true (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      cases p <;> simp [incoming, ready, h] at sub ⊢ <;> omega
    | lf =>
      simp [mask] at sub
      have h := ih false (d/2) bound (by cases p <;> simp at sub ⊢ <;> omega)
      cases p <;> simp [incoming, ready, h] at sub ⊢ <;> omega

theorem aligned (n pos a b lane : Nat) (left : 0 < a) (right : 0 < b)
    (fits : pos + (a-1) + b + 63 ≤ n) (index : lane < 64) :
    pos + lane + a ≤ n ∧ pos + lane + (a-1) + b ≤ n := by omega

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
