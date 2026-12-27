import Channel

open CLean.Channel

private def start : Ring Nat := empty (fun _ => 999)
private def ops : List (Op Nat) := [
  .pop 0, .push 0 10, .push 0 20, .push 0 98, -- initially empty, then full
  .pop 0, .pop 2, .push 0 99,                -- stale observations delay both roles
  .push 1 30, .pop 2, .pop 2, .pop 3, .pop 3] -- reuse slot 0 and drain

private theorem seen : Coherent 2 start ops := by
  simp [ops, Coherent, Observed, step, idle, put, start, empty]

example : Sound 2 start [] (run 2 start ops) := run_sound (empty_valid _) seen
example : (run 2 start ops).delivered = (run 2 start ops).accepted.take (run 2 start ops).state.read :=
  (fifo seen).1

#guard (run 2 start ops).accepted == [10, 20, 30]
#guard (run 2 start ops).delivered == [10, 20, 30]
#guard (run 2 start ops).state.slots 0 == 30
#guard (run 2 start ops).state.slots 1 == 20
#guard (run 2 start ops).state.read == 3
#guard (run 2 start ops).state.write == 3
#guard (run 0 start [.push 0 1, .pop 0]).accepted == []
#guard (run 0 start [.push 0 1, .pop 0]).delivered == []
#guard (run 1 start [.push 0 5, .pop 1, .push 1 5, .pop 2, .pop 2]).delivered == [5, 5]

-- A future publication would allow reading unowned storage. It cannot
-- satisfy the trace theorem's observation hypothesis.
example : ¬ Coherent 2 start [.pop 1] := by simp [Coherent, Observed, start, empty]
example : ¬ Coherent 2 start [.push 1 5] := by simp [Coherent, Observed, start, empty]

example {α : Type} (s : Ring α) (x : α) (cap : Nat) :
    pair cap s (.push s.read x) (.pop s.write) = pair cap s (.pop s.write) (.push s.read x) :=
  commute (Nat.le_refl _) (Nat.le_refl _) _ _

-- At logical cursors 7 and 10 the reader owns slots 3, 0 and 1.
-- The writer can acquire slot 2. One further advance would alias slot 3.
private def wrapped : Ring Nat := ⟨7, 10, fun k => k⟩
example : 8 % 4 ≠ 10 % 4 :=
  (disjoint (s := wrapped) (i := 8) (j := 10) (cap := 4)
    (released := 7) (published := 10) (by decide) (by decide) (by decide) (by decide)).2.2
example : 7 % 4 = 11 % 4 := by decide

-- Machine arithmetic near UINT64_MAX. The producer has one free cell.
private def rollover : Ring Nat := ⟨2^64 - 2, 2^64 + 1, fun _ => 0⟩
example : UInt64.ofNat rollover.write - UInt64.ofNat rollover.read < UInt64.ofNat 4 :=
  (push_guard64 (s := rollover) (cap := 4) (by decide) (by decide) (by decide)).2 (by decide)
example : UInt64.ofNat rollover.write - UInt64.ofNat rollover.read ≠ 0 :=
  (pop_guard64 (s := rollover) (by decide) (by decide)).2 (by decide)
example : (UInt64.ofNat rollover.write % UInt64.ofNat 4).toNat = rollover.write % 4 :=
  slot64 (by decide) (by decide) _
#guard (UInt64.ofNat rollover.write - UInt64.ofNat rollover.read).toNat == 3
#guard (UInt64.ofNat rollover.write % UInt64.ofNat 4).toNat == 1
