# CLean M15 · Reclaiming memory while readers run

**A short guard per reader was the best tradeoff in this experiment.** During continuous growth, reusing one guard for 64 lookups kept 90.8% and 91.5% of M14 read throughput across two runs. Median peak requested memory fell by 43.4% and 44.2%. Every measured online trial released all 64 retired tables before the writer finished.

The cost depends on how the API is used. Pinning and releasing a guard for every lookup preserved only 63.4% and 66.6% of M14 throughput. For a read-heavy service, I would reuse a guard across a short group of requests already available to a worker. Release it before waiting for more work, doing I/O or handing control to unrelated code. Each guard belongs to a single owner.

## What changed

M14 lets a reader capture the current table pointer and finish there even after a resize. Its collector requires an externally established quiet interval. M15 records the epoch in which a reader starts. That extra information lets a collector reclaim old tables during normal service.

Suppose a guard announces epoch 1 and a writer replaces table A with B. A receives retirement tag 1. A scan that sees that guard must keep A because the two numbers are equal. Another reader can enter at epoch 2. Once the first guard clears, the collector can release A while the second reader is still active.

The delicate case is a thread that reads 1 and stalls before announcing it. A scan may miss it entirely. This is safe because the thread must announce successfully before it can read any table pointer. If the collector has already seen its slot empty, the replacement root was already published. The delayed reader can only capture that replacement or a newer table. Its stale epoch may delay a future collection.

**Each lookup observes the map independently.** Two lookups using the same guard can see different values or different table generations. Each lookup retains its own linearization point. If the bounded attempt to obtain a slot fails, cm_get takes the shard lock. A client using cm_pin directly must handle a NULL result. The pool contains 256 slots per map.

## Performance under continuous growth

The experiments used one shared x86-64 host with nine pinned logical CPUs, a 16-shard map, seven readers, one writer and a coordinator. The writer grew the map from 12,288 to 196,608 keys. The readers continuously probed pre-existing keys plus approximately 5% misses. The coordinator attempted collection in response to writer progress. Reads of newly inserted keys were checked after the run.

Each pair below gives the first run and the replication. Rates and memory are medians across throughput trials. Ratios are medians of within-round comparisons. Percentiles came from separate latency trials.

| Measurement | M14 deferred | M15 per lookup | M15 per 64 lookups |
|---|---:|---:|---:|
| Million lookups/s | 588.88 / 574.98 | 378.30 / 387.69 | 533.30 / 492.15 |
| Paired read throughput vs M14 | 100% | 63.4% / 66.6% | 90.8% / 91.5% |
| Median peak MB | 16.26 / 16.26 | 8.93 / 8.93 | 9.19 / 9.06 |
| Read p99, ns | 161 / 180 | 180 / 190 | 170 / 180 |
| Insert p99, ns | 341 / 400 | 351 / 400 | 351 / 391 |
| Insert p99.9, ns | 480 / 551 | 881 / ≤8,191 | 721 / 1,092 |

**How much does collection itself cost?** Against identical M15 guarded code with all collection deferred, online collection retained 95.8% and 96.8% of read throughput. Against per-call pinning, short guards won every one of the 16 paired seven-reader throughput trials during growth. On the warm 49,152-key map with no writer or collector, grouped guards retained 93.3% and 94.0% of M14 throughput.

**The write tail deserves attention.** At seven readers, grouped-guard insert p99.9 was 50% and 98% higher than M14. The slowest individual guarded insertion took 34.32 ms. The shared host makes scheduler effects difficult to separate from allocation, copying and collector contention. The per-lookup result marked ≤8,191 ns falls in the 4,096–8,191 ns histogram bin. With only 64 resizes among 184,320 timed inserts per growth trial, even p99.9 can obscure important resize delays.

**Scope.** Both experiments used synchronous calls. The measurements exclude arrival queues. Each provider can finish a different number of reads while the writer runs. All growth trials had an interval when every reader and the writer overlapped. Individual paired seven-reader guarded throughput ratios against M14 ranged from 0.74× to 1.22× across both runs. The results support a workload-specific choice. They do not establish a latency guarantee or a universally optimal guard length.

## Memory accounting

All 192 measured online growth trials completed with no outstanding retired tables. The final collection after joining freed zero additional tables. The two deferred providers each accumulated 64 tables for their final cleanup per growth trial. Across both runs, the online sweeps released 12,288 generations before the last insertion completed.

| Stage, seven readers | M14 | M15, one guard per 64 reads |
|---|---:|---:|
| Median peak requested bytes, run A | 16,255,040 | 9,193,780 |
| Median peak requested bytes, run B | 16,255,040 | 9,062,704 |
| Before final collection | 16,255,040 | 8,407,296 |
| After final collection | 8,390,720 | 8,407,296 |
| After destruction | 0 | 0 |

The counts include allocations being built before publication and map metadata. They exclude allocator overhead, fragmentation and memory retained internally by the allocator. Resident memory can differ from the requested byte counts. At equal final capacity, the extra metadata and table headers cost 16,576 bytes on this 16-shard map.

A stalled guard can delay reclamation on every shard. The insert-only map still has a finite retention bound. For a nonempty shard with current generation size B and p successful publications, all generations ever published on that shard total 2B + 8p − 272 bytes. The proof bounds p at 56. Therefore the live published chain uses at most 2B + 176 bytes, even with collection completely stalled. A private allocation in progress is additional. The extra eight bytes per header matter to this calculation.

## Proof and tests

The Lean certificate reuses the checked M14 lookup and linearizability results. The typed frontend matches the new C protocol and translates the scan minimum and release comparison. The new proof treats each of the 256 guard samples as a separate observation. It proves that a protected nonempty root remains live exactly once through the last load, and that no sweep can free that root during the read. It also proves that a pass can drain all old tables while all slots are occupied if every sampled epoch is sufficiently new.

The global clock starts at one. Each noninitial publication can advance it once. Across at most 256 shards with at most 55 replacements each, the maximum is 14,081. Deletion, shrinking or resetting a shard would require revisiting this argument.

| Check | Result |
|---|---|
| Lean declarations | 213 audited, including 35 new |
| Guard combinations | 64 subsets × 7 release phases agreed in C and Lean |
| Typed frontend | All 56 compilable mutations rejected |
| Release integrity | All 26 altered packages rejected |
| Concurrent stress | 368,640 reads, 147,456 writes, 612 collector passes across nine shard counts |
| Continuous overlap | Two collectors freed 2,035 retired tables with guards continuously present |
| Forced schedules | Eight interleavings including ten resizes behind a paused reader and 4,096 reads while a writer held the lock |
| Instrumentation | AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer passed. Explicit tracking finished with zero outstanding bytes. LeakSanitizer was disabled. |
| Measurement archive | 600 measured trials, more than 2.08 billion reads and 70,778,880 inserts across the throughput and latency passes |

**Trust boundary.** The proof establishes properties of the modeled protocol. It assumes correspondence between native C atomics and the ordered observations, correct ownership, clock accounting, lock exclusion and exclusive final shutdown. The translation frontend, native writer and migration, list implementation, fallback, compiler, ABI, allocator and pthreads remain trusted. No end-to-end executable proof is claimed.

## Next experiment

Vary guard length and collection frequency independently under an open-loop arrival stream. Record queueing and service times separately for ordinary writes, writes that trigger growth, and sweeps. Include a deliberately stalled guard and a working set larger than the last-level cache. Choose the fastest configuration that meets an explicit write-tail and memory budget.
