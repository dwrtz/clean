# Eight-slot SPSC channel

A producer sends unsigned 64-bit words to a consumer through eight reusable
slots. No allocation or copying of the queue is required. Each call makes
a single attempt. A failed push leaves the item with its caller. A failed
pop leaves the caller's output untouched.

From the repository root, build CLean and run the checks.

```sh
make
sh examples/channel/tests.sh ./build/clean
```

The script checks the proofs, runs native tests with the selected compiler
(`CC`, defaulting to FTLC), then verifies that a changed admission test, slot
calculation and memory order are rejected. The native test starts both
cursors four positions before rollover, fills and drains the queue, then
starts again and passes 200,000 numbered words between two threads. A
20-second process alarm bounds the test.

To inspect the generated terms or replay just the proofs, use fresh outputs.

```sh
./build/clean bind examples/channel Bindings.clean build/ChannelTerms.lean
./build/clean verify examples/channel/project.clean build/channel
```

## Using the header

Include `channel.h` and declare a `struct channel` with its required
alignment. Initialize once before sharing, usually with
`channel_init(&queue, 0)`. Exactly one producer calls
`channel_push(&queue, word)`. Exactly one consumer calls
`channel_pop(&queue, &word)` with a private, writable destination.
Both functions return one on success and zero on rejection. Stop both
threads before reinitializing or releasing the channel.

## Proof boundary

`Bindings.clean` reads the two guards, two slot expressions and two
counter increments directly from `channel.h`. The reviewed constant
`CHANNEL_CAP` is 8. A digest pins the rest of the header, including this
definition and the atomic memory orders. The project combines the extracted
definitions with [CLean's channel model](../../toolchain/Channel.md).

`Observation.lean` assumes logical cursors satisfy
`released ≤ read ≤ published ≤ write ≤ released + 8`. A producer sees
`released` and the consumer sees `published`. These observations may be
stale. Under this assumption `Agreement.lean` proves the following.

- Unsigned guards agree with the logical admission conditions. Indexing
  and counter increments remain correct across every 64-bit rollover.
- Given a valid abstract queue, an admitted push appends the new value
  without changing unread slots. An admitted pop reads the FIFO head.
- If both sides are admitted their physical slots are in bounds and distinct.

[Ordering.lean](Ordering.lean) then connects the four atomic orders
in the exact C header to a [release/acquire execution graph](../../toolchain/ReleaseAcquire.md).
For successful calls the observation windows follow from machine-word
guards, read-read coherence and acyclicity. The graph orders every
cross-thread conflict on a payload slot, including reuse after rollover,
and identifies the unique visible write for each read.

The graph assumes single-owner cursors, correct initialization,
sequencing, atomic read provenance, coherence and the visible-write
rule. The proof does not cover the entire C11 memory model, native
instruction lowering or progress.
