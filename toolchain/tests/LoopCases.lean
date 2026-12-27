import Loop

open CLean.Loop

-- Compact the right lane into the beginning of the same buffer. The last
-- read may reach UINT32_MAX. One additional iteration would wrap.
private def stereo : Span := ⟨.fixed 2, 2, true⟩
private def headCell : Access := ⟨0, .fixed 1, 0⟩
private def right : Access := ⟨0, .fixed 2, 1⟩
private def takeRight : Copy := ⟨headCell, some right⟩
private def compact : Kernel := ⟨2^31, 1, [stereo], [takeRight]⟩
private def sample : Heap Nat := fun b i => 100 * b + i + 1

#guard stereo.length 0 1 == 0
#guard stereo.length (2^31) 1 == 2^32
#guard right.raw (2^31 - 1) 1 == 2^32 - 1
#guard compact.safe
#guard !({ compact with limit := 2^31 + 1 }).safe
#guard !({ compact with limit := 0 }).safe
#guard !({ compact with strideLimit := 0 }).safe
#guard !({ compact with strideLimit := 2^32 }).safe
#guard run 0 compact 0 1 sample 0 0 == sample 0 0
#guard (List.range 6).map (run 0 compact 3 1 sample 0) == [2, 4, 6, 4, 5, 6]

private theorem compact_ok : Correct compact := sound (by decide)

example (initial : Heap UInt32) {n i : Nat} (count : n ≤ 2^31) (hi : i < n) :
    run 0 compact n 1 initial 0 i = initial 0 (i * 2 + 1) := by
  simpa [takeRight, headCell, right, Copy.value, Access.index, Factor.value] using
    compact_ok.value 0 initial (c := takeRight) (stride := 1) ⟨count, by decide, by decide⟩
      (by simp [compact]) hi

example (initial : Heap UInt32) {n j : Nat} (count : n ≤ 2^31) (hj : n ≤ j) :
    run 0 compact n 1 initial 0 j = initial 0 j := by
  apply compact_ok.frame 0 initial ⟨count, by decide, by decide⟩
  intro c hc i hi _
  have : c = takeRight := by simpa [compact] using hc
  subst c
  simpa [takeRight, headCell, Access.index, Factor.value] using
    Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hj)

-- Runtime stride and zero fill in one body. The spacing between writes
-- and every cell of the read-only input must be preserved.
private def scatter : Copy := ⟨⟨0, .stride, 0⟩, some ⟨2, .fixed 1, 0⟩⟩
private def clear : Copy := ⟨⟨1, .fixed 1, 0⟩, none⟩
private def mixed : Kernel :=
  ⟨512, 64, [⟨.stride, 1, true⟩, ⟨.fixed 1, 1, true⟩, ⟨.fixed 1, 1, false⟩], [scatter, clear]⟩

#guard mixed.safe
#guard (List.range 6).map (run 0 mixed 3 2 sample 0) == [201, 2, 202, 4, 203, 6]
#guard (List.range 4).map (run 0 mixed 3 2 sample 1) == [0, 0, 0, 104]
#guard (List.range 4).map (run 0 mixed 3 2 sample 2) == [201, 202, 203, 204]
#guard run 0 mixed 3 64 sample 0 128 == 203
#guard !({ mixed with strideLimit := 2^32 - 1 }).safe
#guard !({ mixed with body := [scatter] }).safe
#guard !({ mixed with body := [scatter, clear, clear] }).safe
#guard !({ mixed with body := [scatter, {clear with src := some scatter.dst}] }).safe
#guard !({ mixed with body := [scatter, clear, ⟨⟨2, .fixed 1, 0⟩, none⟩] }).safe
#guard !({ mixed with body := [{scatter with src := some ⟨3, .fixed 1, 0⟩}, clear] }).safe

-- Reject expansion that could overwrite unread input, an undeclared lane,
-- and overlapping iteration spans, even when every pointer is in range.
#guard !({ compact with body := [⟨right, some headCell⟩] }).safe
#guard !({ compact with spans := [{stereo with width := 1}] }).safe
#guard !({ compact with limit := 1, spans := [{stereo with width := 3}] }).safe

-- The largest unsigned count can still reach the exit guard exactly.
private def fill : Kernel := ⟨2^32 - 1, 1, [⟨.fixed 1, 1, true⟩], [⟨headCell, none⟩]⟩
#guard fill.safe
#guard !({ fill with limit := 2^32 }).safe
example : Reaches 0 fill (2^32 - 1) 1 sample (2^32 - 1) 4294967295
    (run 0 fill (2^32 - 1) 1 sample) :=
  ((sound (k := fill) (by decide)).terminates 0 sample (n := 2^32 - 1) (stride := 1)
    ⟨by decide, by decide, by decide⟩).1
