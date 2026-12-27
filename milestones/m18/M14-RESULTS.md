# CLean M14 · Lock-free reads on a growing map

**With eight workers reading uniform keys, the new C implementation delivered 10.60× and 11.47× the throughput of the previous scalar implementation.** Against the same new layout with the read mutex restored, it delivered 8.85× and 9.11×. These results support removing the read mutex for read-heavy maps. They do not imply a tenfold gain from adding threads. The eight-worker improvement over one worker on M14 itself was 4.14× and 4.65×.

My recommendation is to use M14 for shared, read-heavy maps with stable keys and frequent lookups. Keep the original provider available for write-heavy workloads and for systems where long intervals between safe reclamation points would be too expensive.

## Why the design is fast

The map already had two useful restrictions. A key stays in its slot until growth, and every resize more than doubles the slot count. A reader can therefore load a table pointer once, probe that table and finish there even if a writer has published several larger tables in the meantime.

A successful scalar lookup uses one atomic root load, one or more atomic key loads and a single atomic value load. It writes only to the caller's private output. It never acquires a mutex, increments a reader count, announces a hazard pointer or retries on resize. All shared loads in the scalar path are sequentially consistent. The compiled x86-64 lookup contained no call, locked instruction, atomic exchange or fence instruction. The object inspection is a regression check for this build.

Writers serialize by shard. An insertion sets the value before publishing a previously empty key. An overwrite publishes a new value. A resize copies the old table privately, inserts the new key, then publishes the new root. The previous table freezes. This design excludes deletion, shrinking and slot reuse.

## Throughput and tail latency

Pairs show the first experiment / replication on one shared x86-64 host. Rates are medians of 12 throughput trials in millions of operations per second. Speedup is the median of within-round ratios. It can differ from a ratio of the displayed medians. Each row uses eight workers.

| Keys | Reads | M13 scalar | M14 scalar | Speedup | M14 vs locked M14 |
|---|---:|---:|---:|---:|---:|
| Uniform | 100% | 28.72 / 25.67 | 288.29 / 342.42 | 10.60× / 11.47× | 8.85× / 9.11× |
| Uniform | 99% | 27.98 / 26.71 | 256.13 / 262.50 | 9.84× / 9.53× | 8.60× / 8.94× |
| Uniform | 80% | 23.27 / 22.62 | 67.93 / 59.66 | 2.88× / 2.65× | 2.85× / 3.02× |
| Uniform | 0% | 23.91 / 35.48 | 20.48 / 27.99 | 0.91× / 0.90× | 0.99× / 1.02× |
| Hot key | 100% | 15.86 / 15.43 | 433.10 / 401.59 | 26.22× / 25.88× | 22.58× / 23.62× |
| Hot key | 80% | 13.07 / 16.11 | 32.13 / 38.52 | 2.54× / 2.54× | 2.27× / 2.36× |

**Read latency.** At eight uniform readers, pooled lookup p99 fell from 2,774 / 942 ns to 190 / 171 ns. At 99% reads, lookup p99 fell from 1,382 / 1,082 ns to 180 / 181 ns. The latency pass timed each scalar operation separately, including clock and harness overhead.

**Write cost.** Uniform overwrite-only throughput fell about 9–10%. On hot traffic with 20% overwrites, read p99 fell from 18.98 / 15.52 µs to 0.301 / 0.270 µs, while write p99 rose from 20.07 / 16.28 µs to 23.01 / 20.03 µs. One M14 worker was faster than eight on this mixed hot-key workload. Removing the reader mutex leaves contention for writes to that key.

**Scope.** The experiments used a warm, prefilled 49,152-key map with 16 shards. They covered 1, 2, 4 and 8 pinned workers, uniform and hot keys, four read fractions and three builds. About 5% of reads missed. All timed writes replaced existing values. Timed work excluded initial allocation, growth, collection and external queues. The M13 baseline was its scalar API. M13's adaptive batching and its open-loop 50 µs target were outside this comparison.

The two sweeps measured 368,640,000 throughput requests and 184,320,000 separately timed calls. All observations were retained. Some submillisecond trials had incomplete overlap between workers. Restricting the eight-reader uniform comparison to trials with a common interval across all workers in each build gave 10.70× / 11.47×. Other jobs, including compilation and tests, ran on the shared host during parts of this work. Host contention and cache residency limit extrapolation. The archive includes every configuration, timing histograms and the benchmark runner.

## Memory and reclamation

Retaining older tables makes the fast read path possible. The tradeoff is explicit in the measurements below for 16 shards after inserting 49,152 distinct keys.

| State | Allocator-requested bytes |
|---|---:|
| M13 after growth | 2,099,008 |
| M14 before collection | 4,192,320 |
| M14 after collection | 2,099,264 |
| M14 released by collection | 2,093,056 |

The owner stopped access before collection. It released 144 retired tables. A second collection released none. The map remained usable, grew to 98,304 keys and was collected and tested again. Across both providers and three shard counts, all six measured lifecycles returned to zero tracked blocks and bytes. The figures exclude allocator overhead, fragmentation and resident-page effects.

Lean proves that published table storage, including the retired generations of a nonempty shard, stays below twice its current generation's requested bytes. Before a resize is published, the new private allocation is additional. Existing-key updates do not grow the chain. Collection is optional during operation. Destruction also releases the whole chain.

**Safety requirement.** Before either collection or destruction, stop admitting work and wait for all users to finish, including readers paused before their final load. The C API relies on the caller to establish this quiet interval. Taking the writer mutex alone is insufficient.

## What Lean establishes

Suppose a reader captures table A. A writer changes key 44 from 440 to 441, grows the map into table B, then changes 44 again to 442 in B. The reader can return 441 after the writer has finished. The reply was valid just before publication of B. A new lookup returns 442.

The proof constructs that read position from the sampled loads. It establishes the following properties for the model.

- The typed reader extracted from the C source routes to the correct shard. A probe finishes after at most the captured capacity in key loads and at most one value load. Other threads may perform arbitrarily many modeled commits between those loads.
- Every skipped collision remains present. A miss preserves the fallback. A hit returns the value in the captured generation at its terminal observation.
- Each admitted finite history has a sequential witness preserving visible call and response order. The witness also covers incomplete operations. A delayed reader can be placed before the first replacement of its captured table.
- The allocation guard prevents size overflow. No previously live generation is reclaimed during an active span in the lifetime model. Quiescent collection preserves the current generation. Quiescent destruction accounts for every successful allocation exactly once.

The proof concerns bounded work by the reader itself. It cannot bound wall-clock time if a thread is descheduled. The scalar API has this property. Batch groups and writers still use a mutex.

## Validation and limits

The standalone certificate passed 178 named declaration audits, including 56 new in M14. The verifier rejected 23 altered but compilable reader variants at the typed frontend. Separate release checks rejected 26 changed packages. C and Lean agreed on all 20 outcomes in the resize simulator.

In instrumented concurrency tests, readers completed 12,288 lookups while the corresponding writer held the shard mutex. Paused readers remained safe through ten root replacements. The standard stress trace exercised 368,640 concurrent reads and 147,456 writes across nine shard counts. The existing dispatch client also reproduced its 273,408-request trace. AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer checks passed. LeakSanitizer was disabled on the host. Resource evidence comes from explicit allocation tracking.

The typed C reader and the modeled publication, history and lifetime rules are connected in Lean. The translation frontend, correspondence between C atomic behavior and sampled frames, native writer and migration code, compiler, ABI, allocator, pthreads and caller-supplied quiescence remain trusted. The release has no end-to-end machine-code proof.

## Next experiment

Run the M13 open-loop harness against both providers with a working set larger than the last-level cache. Measure arrival-to-reply latency for reads and writes separately, include periods of live growth and report peak retained bytes. The key question is whether the advantage survives cache misses, bursts and a fixed write-latency budget.
