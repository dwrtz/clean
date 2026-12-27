# Ordering the SPSC payload accesses

[ReleaseAcquire.lean](verify/ReleaseAcquire.lean) models execution graphs
for a bounded ring with one writer and one reader. Each cursor has one
owner. The shared payload slots are ordinary non-atomic words. The theorem
concerns **every conflicting pair of successful payload accesses** in
every finite graph satisfying the stated assumptions.

## Events and obligations

Each successful operation has an observation of the peer cursor, a payload
access and a release of its own cursor. Operations on each side are numbered
from zero. The initial machine cursor can be any unsigned 64-bit value.
An observation records the identity of its source modification, as a
count of completed peer operations. Zero identifies initialization.
The same cursor bits can recur after rollover, so knowing the bits alone
would be insufficient.

`HB` contains sequenced-before edges on each side, a synchronizes-with
edge from the particular release store read by an acquire load, and
transitive paths. No ordering follows from equal addresses or equal cursor
values alone. `Coherent` imposes the following constraints.

- Observations refer to initialization or a peer store in the history.
- On a given thread, successive observations of the peer move forward
  or stay on the same modification in that cursor's modification order.
- Happens-before is acyclic.

`Passed` imposes only the two unsigned machine-word admission tests.
`Execution` also requires a positive capacity less than 2⁶⁴ dividing
2⁶⁴. The proof uses the modulo-address and distance lemmas from
[Channel.lean](verify/Channel.lean).

## What follows

1. The observation windows follow by induction. A successful consumer
   must have observed at least one more publication than its previous
   delivery count. A writer reaching the capacity distance would see
   exactly the full condition, even across rollover. A contradictory
   future observation would form a happens-before cycle.
2. A read at position `j` follows the write at that position through
   the consumer's acquire. If the cursor observed a later publication,
   sequenced-before covers the earlier writes too.
3. A later write to that physical slot is at least one capacity ahead.
   The producer must have acquired a release after the preceding read.
   This gives the other direction of happens-before. `racesExcluded`
   covers both directions with the actual modulo addresses.
4. `visible` proves that the write at `j` is the unique preceding
   side effect at that address with no intervening write. If payload
   loads return the value of a visible side effect, `fifo` gives equality
   between the jth delivered value and the jth accepted value, including
   repeated payload values.

[Regression cases](tests/ReleaseAcquire.lean) construct a coherent graph
with stale observations, repeated slot reuse and a counter rollover.
They also show a pair of unordered accesses when either the publication
or the retirement handshake is weakened. Run them from the repository
root after building CLean.

```sh
LEAN_PATH=build/verify lean -j2 -DwarningAsError=true toolchain/tests/ReleaseAcquire.lean
sh examples/channel/tests.sh ./build/clean
```

## C interface and assumptions

The [eight-slot example](../examples/channel/Ordering.lean) checks the
exact C header against a layout parameterized by four atomic orders.
The two producer and two consumer operations must have the orders that
enable their graph edges. The [binding file](../examples/channel/Bindings.clean)
provides the unsigned guards, slot expressions and cursor updates.
The example instantiates race freedom and unique visibility for those
source bindings.

The graph models the release/acquire fragment used by this particular
algorithm. Single-writer cursor ownership, correct initialization before
concurrent use, source-level sequencing, read-read coherence, atomic
load provenance, acyclicity and the non-atomic read rule are assumptions.
The caller must provide separate consumer output storage and keep the
ring live. Failed calls perform no payload access and are projected away.
The proof does not establish a full C11 memory-model semantics,
compiler lowering to atomics, hardware coherence or progress.
