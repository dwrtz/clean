# Bounded single-producer, single-consumer channels

[Channel.lean](verify/Channel.lean) models a ring of arbitrary values with one writer and one reader. `read` counts completed reads and `write` counts published writes. A logical position `i` addresses slot `i % cap`. The list in `Valid` describes pending data in FIFO order. Executing an operation uses only the ring, its arguments and the observed peer cursor.

```lean
import Channel
open CLean.Channel

def initial : Ring Nat := empty (fun _ => 0)
def events : List (Op Nat) := [
  .push 0 7, .push 0 8, .pop 2, .push 1 9, .pop 3, .pop 3]

example : Coherent 2 initial events := by
  simp [events, Coherent, Observed, step, put, initial, empty]

#guard (run 2 initial events).delivered == [7, 8, 9]
```

After `make`, save the snippet as `Example.lean` and run `LEAN_PATH=build/verify lean Example.lean`. [ChannelCases.lean](tests/ChannelCases.lean) also covers rejected operations, stale observations, repeated values, wrapped slots and unsigned cursor rollover.

## Ownership and order

- A producer observing a released cursor `r ≤ read` may write when `write < r + cap`. A consumer observing a published cursor `w ≤ write` may read when `read < w`. Old observations may delay progress. A failed guard leaves all storage and both cursors unchanged.
- `disjoint` proves that all slots in the two admitted intervals `[read, w)` and `[write, r + cap)` are in bounds and disjoint after taking remainders. `push_safe` preserves every unread slot. `pop_safe` returns the oldest pending value. `commute` proves that swapping a push and a pop with fixed observations preserves the final ring and both streams.
- `run_sound` covers arbitrary finite sequences satisfying `Coherent`. It proves `initial queue ++ accepted = delivered ++ final queue`, the capacity bound and one cursor advance per successful operation. From an empty start, `fifo` identifies the delivered stream as exactly the prefix ending at the read cursor. Equal values at distinct positions remain distinct events.

## Applying the model to C

A caller must establish single ownership of each cursor, initialization before publication and completion of the read before reuse. In a typical implementation the producer stores its cursor with release ordering after filling a slot. The consumer acquires the publication before reading and releases its own cursor after reading. The producer acquires the release before overwriting. The proof assumes these ordering and visibility guarantees. It does not derive them from C11, verify a compiler or guarantee progress.

The logical cursors are unbounded. For wrapping 64-bit cursors, `distance64` requires an ordered pair less than one counter period apart. `push_guard64` and `pop_guard64` state the exact observation windows for the unsigned subtraction tests. In particular the consumer's observation must be at least its own cursor for that test. A caller must justify those stronger bounds separately from `Coherent`. For `slot64`, capacity must fit in 64 bits and divide the counter period, as a positive power of two does.

The [release/acquire proof](ReleaseAcquire.md) derives the observation windows and payload ordering for the single-writer execution graphs of the [channel example](../examples/channel/README.md). Its assumptions include read provenance, read-read coherence and acyclic happens-before. These conditions are stronger than the abstract queue's `Coherent` predicate.
