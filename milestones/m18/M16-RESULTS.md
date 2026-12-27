# CLean M16 · Incremental resizing

**Keep M15 as the default. Choose M16 for workloads where individual resize pauses dominate and extra memory is available.** With seven readers and 16 shards, the median insertion that switched tables fell from about 48 µs to 0.43 µs. Across all inserts, calls taking at least 100 µs fell 71% in one run and 77% in the replication. The tradeoff was 26–31% less insert throughput, a slower p99.9 and roughly three times the requested storage after collection.

The strongest case for M16 was a single large shard. With seven readers, the slowest insertion in a trial improved in 19 of 20 paired comparisons. The median of those trial maxima fell from 4.157 / 3.668 ms to 0.353 / 0.311 ms. On 16 shards the corresponding win count was 9 of 20.

## Where the pause went

M15 allocates, initializes, rehashes and publishes a replacement in a single write. M16 reserves a private table earlier and spreads the work over subsequent distinct insertions. Each insertion initializes up to 16 destination cells or scans up to eight old slots. An update behind the copy cursor also changes the private table. The writer finishes the final seven source slots, adds the triggering key and publishes the new table in one operation.

Readers continue to load a single root and search only that generation. The prior epoch protocol protects a delayed reader until its guard is released. An overwrite cannot advance the copy cursor. If new keys stop arriving, the private allocation may remain indefinitely.

The following measurements use one writer, seven readers holding a separate guard per 64 lookups each, an online collector and 16 shards. Each pair gives run A / run B on the same shared x86-64 machine.

| Measurement | M15 | M16 |
|---|---:|---:|
| Median insert that publishes a table | 47.460 / 49.123 µs | 0.451 / 0.411 µs |
| p99 of publishing inserts | 472.660 / 261.427 µs | 1.001 / 1.002 µs |
| Median of all inserts | 100 / 90 ns | 200 / 200 ns |
| p99 of all inserts | 340 / 330 ns | 471 / 461 ns |
| p99.9 of all inserts | 0.771 / 0.651 µs | 2.073 / 9.724 µs |
| p99.99 of all inserts | 125.956 / 114.309 µs | 57.015 / 50.655 µs |
| Slowest insert observed | 4.491 / 3.288 ms | 9.188 / 4.044 ms |
| Inserts taking at least 100 µs | 284 / 243 | 82 / 56 |
| Inserts taking at least 1 ms | 52 / 25 | 43 / 5 |
| Median million inserts/s | 7.75 / 10.75 | 5.63 / 6.56 |
| Median million reads/s | 526.91 / 554.54 | 568.63 / 513.12 |
| Read p99 | 171 / 160 ns | 180 / 170 ns |

**Why the percentiles disagree.** Only 700 of 1,884,160 timed inserts per provider and run published a new table. Moving the migration work out of those 700 calls reduced the frequency of very long pauses. It also made many ordinary calls more expensive. Calls taking at least 10 µs increased from 1,231 / 1,153 to 1,471 / 1,618. The slowest M16 calls occurred during copying in A and initialization in B. Neither maximum occurred at publication.

The median within-round ratios for M16 were 69.1% / 73.5% of M15 insert throughput and 101.3% / 93.3% of read throughput. These values can differ from ratios of the displayed medians. On a single shard the paired rates were 85.4% / 90.7% for inserts and 102.1% / 103.9% for reads. Writer-only runs also lost throughput. The slowdown exists even without readers or an online collector.

## Memory and page faults

| Requested bytes, 16 shards and seven readers | M15 | M16 |
|---|---:|---:|
| After initial fill and collection | 444,672 | 1,231,224 |
| Median peak, run A | 9,455,928 | 25,446,792 |
| Median peak, run B | 9,062,704 | 25,971,096 |
| After final collection | 8,407,296 | 25,184,640 |
| Private successors included in the final total | 0 | 16,777,344 |
| After destruction | 0 | 0 |

The additional storage belonged to successors being built. All 2,960 retired tables in 80 online M16 trials were freed before the writer finished. There was no retired backlog at the final sweep. The byte counts are explicit allocation requests, including untouched portions of private tables. Actual resident memory and allocator overhead were outside the measurement.

The stopping point matters. In the single-shard diagnostic, both implementations requested 8,405,256 bytes at exactly 131,072 keys after collection. The next distinct key led M16 to reserve another 16,777,224 bytes. After each sweep through 196,608 keys it still held 25,182,480 bytes. This follows from the design. Immediately after switching tables, the new occupancy is already at the threshold for starting another private build on the next insert.

**First access to pages explains part of the cost.** In a separate single-writer diagnostic, 31,212 of 504,888 continuing initialization calls incurred a minor page fault. Their median duration was 1,182 ns, compared with 150 ns for the others. A control that touched each page during allocation moved those faults into reservation calls. Insert p99.9 improved from 2,493 to 621 ns while the slowest insertion worsened from 0.381 to 1.314 ms. This diagnostic isolates a plausible contributor. It does not explain every slow call under concurrent load.

## Verification

The generated Lean schedule and private-table model cover the following properties.

- The initialization and copy ranges cover the entire destination and source in time for the next publication. They remain within their allocations.
- The private table represents exactly the occupied entries in the scanned prefix, including subsequent overwrites and inserts into previously empty slots.
- A successful switch preserves every earlier mapping, adds the triggering key and yields a searchable table. A failed reservation leaves the modeled state unchanged.
- The projected writer history composes with guarded read linearizability and retention. The unpublished successor is distinct from published and previously released allocations at shutdown.

The certificate passed 253 named declaration audits, including 40 new in M16. Native and Lean schedule counts matched on 6,912 writes across nine shard counts. The Clang profile rejected 98 altered programs that still compiled. Release checks rejected 31 modified packages.

The stress suite included 492 teardowns during unfinished migration, 2,048 deliberately colliding keys, 562 mirrored inserts, 578 mirrored overwrites, 23 allocation failures and nine initialization failures. Readers completed 10,240 lookups while the corresponding writer was paused under lock. The instrumented tests returned to zero tracked bytes. AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer passed. LeakSanitizer was disabled on this host.

**Limit of the guarantee.** The bound is on source visits and destination searches per new key. A search can encounter a long collision cluster. Allocation, first access to pages, waiting on locks and scheduling remain variable. The formal proof depends on correspondence between the native C program and the model, including buffer operations, atomics, allocator behavior, mutex exclusion, guard ownership and exclusive final shutdown. The frontend and compiler remain trusted. This is a certificate for a specific map and protocol.

## How to interpret the measurements

Two paired sweeps ran 320 measured trials across one or 16 shards, writer-only and concurrent configurations, and separate throughput and latency passes. Each trial grew from 8,192 to 196,608 keys. Readers used pre-existing keys and a miss stream. The writer inserted distinct keys. The harness verified all final mappings. The archived data cover 60,293,120 measured writes and over 1.55 billion reads. Calls were synchronous on a shared host, so the results include scheduling noise and exclude external queues. Measured phases were assigned by a separately checked occupancy calculation to avoid injecting instrumentation into the timed provider.

## Recommended next experiment

Test a segmented successor that allocates smaller regions only when needed. Compare it with the current schedule and a later reservation threshold at the same key counts. Keep the one-shard and 16-shard controls. Track memory after growth stops, ordinary write throughput, p99.9, p99.99 and the frequency of calls above 100 µs. The goal is to preserve the reduction in long pauses without continuously paying for the entire next table.
