# CLean M12 · When batching pays for a lock

**At eight workers, 64-request batches delivered 2.29× the throughput of eight scalar workers on uniform traffic in both runs.** The harder comparison is against a single scalar worker, which avoids mutex contention. The eight-worker batch implementation beat that baseline by 1.32× and 1.80×. Collecting requests into a batch was outside the measurement.

If 64 independent operations are already available, start with two workers and retest at four and eight on the target machine. If callers need answers immediately, keep the scalar API. If one key dominates the workload, try a single worker first.

## What changed

The C API accepts up to 64 operations. A 256-byte array holds a head index for each possible shard. A 64-byte array links the requests. The grouping loop visits requests backwards and pushes each slot onto the front of its shard's chain. Following a chain restores the original order, even for several updates to one key. A slot number doubles as the destination for the reply.

The caller acquires a shard mutex once, executes the entire chain, releases it and moves to the next occupied shard. A single request or a single shard bypasses the grouping loop. This design adds no heap allocation for grouping. Individual tables can still allocate when they grow. The M9 table and allocator objects are byte-identical to those used by M11.

On a fixed uniform trace, 163,840 scalar acquisitions fell to 40,316 with 64-request batches. Four-request batches still needed 149,192 acquisitions. Their grouping cost outweighed the savings at every tested worker count on uniform traffic in both runs.

## The performance tradeoff

Each cell reports **initial run / replication**. Rates are median aggregate millions of individual requests per second. Speedups are medians of paired round ratios, so dividing the reported rates can give a different value. The p99 column measures the entire 64-request call in microseconds.

| Traffic | Workers | Scalar M11 | Batch of 64 | vs same workers | vs one scalar worker | Batch p99, µs |
|---|---:|---:|---:|---:|---:|---:|
| Uniform | 1 | 40.66 / 51.78 | 41.00 / 52.98 | 1.05× / 1.05× | 1.05× / 1.05× | 2.35 / 9.16 |
| Uniform | 2 | 29.00 / 38.48 | 64.75 / 74.26 | 2.20× / 1.99× | 1.28× / 1.47× | 12.04 / 19.19 |
| Uniform | 4 | 31.70 / 40.87 | 54.94 / 84.27 | 2.06× / 2.12× | 1.52× / 1.69× | 25.82 / 35.89 |
| Uniform | 8 | 21.27 / 40.06 | 53.01 / 93.12 | 2.29× / 2.29× | 1.32× / 1.80× | 39.56 / 60.83 |
| Hot key | 8 | 13.87 / 19.23 | 56.35 / 62.24 | 4.17× / 3.25× | 0.73× / 0.75× | 54.02 / 62.11 |
| Growth | 8 | 8.53 / 16.06 | 13.46 / 23.89 | 1.58× / 1.64× | 1.03× / 1.45× | 461.15 / 685.80 |

**Uniform traffic.** Two workers led the first run and eight led the replication. Four workers beat a single scalar worker in 18 and 17 of 20 paired rounds. The speedup over eight scalar workers repeated more closely than the absolute speeds did. Host speed varied considerably even within a run.

**Hot key.** Roughly 90% of requests went to one key. Batching reduced competition for the mutex, but eight workers still lost to a single scalar worker. One worker with 16 requests per call won both runs at 99.90 and 108.31 million requests per second.

**Growth.** Inserting 49,152 distinct keys into a fresh map included migrations and allocation. The eight-worker improvement over one scalar worker was small in the first run. A batch can encounter several growing shards before any reply is available to the caller.

**Latency.** With two workers on uniform traffic, scalar p99 was 0.35 / 0.84 µs. Batches of 16 took 2.92 / 8.74 µs, and batches of 64 took 12.04 / 19.19 µs. Every item waits for its call to return. Dividing the call latency by 64 would understate that wait. The timings include grouping, mutex waits and writing all results. They exclude external queues and the time a service might spend collecting requests.

### Measurement design

Each experiment crossed three workloads, four worker counts and five APIs. The controls used the original M11 scalar object with symbol names changed and its code section checked for identity. M12 used batch sizes 1, 4, 16 and 64. All cases used 16 shards, the same inputs and pinned workers on one Linux AMD EPYC 9V74 host with nine logical CPUs. Mixed cases started from 49,152 prefilled keys with 80% reads and 20% updates.

Each configuration ran for 20 throughput rounds and 10 separate latency rounds per experiment. Combined, they measured 301,465,600 throughput requests and 70,184,960 timed API calls. The harness checked results and final contents. Both runs used the same binary and schedule seed. This is a replication on one shared host, with no guarantee that the same worker count will win elsewhere. The archive includes distributions, raw histograms and reproduction commands under `bench/`.

## What another client can observe

Open the offline history viewer at **history 003**. The map starts empty with eight shards. In call 2, the writer's first two requests are a write of 1310 to key 2 and a write of 1311 to key 1. In call 0, the reader gets 1311 twice from key 1 and misses key 2.

| Step in one legal replay | Action |
|---|---|
| 1 | Call 2 takes shard 1 and writes 1311 to key 1. |
| 2 | Call 0 takes shard 1 and reads 1311 twice. |
| 3 | Call 0 takes shard 2 and misses key 2. |
| 4 | Call 0 takes shard 5 and handles its remaining requests. |
| 5 | Call 2 takes shard 2 and writes 1310 to key 2. |

If the reader ran first as a whole, it could not see 1311. If the writer ran first as a whole, key 2 would be present. The proof in `CM.BatchWitness.non_atomic` rules out all permutations of intact calls for the checked pattern, including the other calls in this record. The replay gives one possible order of shard groups inferred from recorded intervals and replies. The harness did not record the exact lock order.

**Individual operations are linearizable in the model.** Every operation in a batch is outstanding over the same call interval. Same-shard requests retain input order. Every completed slot gets one reply, even when another insertion fails. A caller needing a consistent multi-key snapshot must use a different protocol.

## What the checks establish

- **Lean.** `Batch.verified` covers arbitrary admitted finite schedules, including incomplete calls and allocation failures. It establishes an execution, shard invariants, individual linearizability, correct slot assignment and safe retirement after quiescence. `Batch.interleaved` handles orders related to an admitted schedule by swaps of independent shard operations with each request's allocation outcomes held fixed. The assembled proof passed 96 declaration audits. Adding the model and history checks raised the total to 109.
- **Native histories.** A Lean checker accepted a legal witness for each of 128 recorded histories covering 896 calls, 1,792 groups and 4,224 individual replies. In 125 histories calls overlapped, and 42 included three-way overlap. Exhaustive search found 15 for which no order of whole calls matched. The checker rejected 15 altered inputs. The native history tests rejected seven inconsistent cases.
- **Native stress.** The instrumented run checked 413,414 items in 10,385 batches. All 116,332 group locks matched unlocks. It freed all 4,081 tracked backing allocations, destroyed 1,280 mutexes across 144 maps and joined all 420 threads. The tests injected failures into each of the two growth allocations. AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer runs passed. LeakSanitizer was disabled on this host. The allocation counts come from explicit tracking.
- **Release integrity.** The original verify and replay controls passed. The verifier rejected 29 altered packages, including a dropped request, incorrect destination slot and omitted lock. The pinned input and artifact checks can reject changes before proof checking. This test measures tamper detection.

**Remaining trust.** The table operation comes from the C frontend. The handwritten C mutex and batch adapters are pinned and tested against a Lean model. Their full correspondence to the model is still assumed, as are the toolchain, ABI, allocator and mutex semantics. The caller must keep buffers disjoint and the map alive until all calls return. The release makes no starvation or machine-code correctness claim.

## Next experiment

Measure time from each request's arrival through its reply under a controlled arrival rate. Compare immediate scalar calls, batches already supplied by the caller and a dispatcher that flushes at either a size cap or an age limit. Sweep offered load and count the queued and unfinished requests. Choose the maximum sustainable throughput at a stated request p99 budget. That would tell us whether the bulk throughput gain survives the wait to fill a batch.
