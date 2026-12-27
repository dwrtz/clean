# CLean M11 | A linearizable concurrent hash table

**M11 passed.** I used the M9 C table unchanged, split keys among independently growing tables and put each table behind its own mutex. Lean proves that every finite history in this model admits a legal sequential explanation that respects the observed order of nonoverlapping calls. The proof includes overlapping reads, inserts, updates, resizes, allocation failures and safe shutdown after the callers finish.

**The performance result depends on contention.** With eight callers and uniformly distributed traffic, 16 independent locks delivered 42.33 million operations per second. A single lock over the same 16 tables delivered 12.80 million. The median of paired ratios was 3.21×. One caller with the 16-lock implementation reached 48.96 million. Sharding helped an application that already had many callers. It gave no throughput reason to parallelize this sequential stream of map operations.

## Which workload benefits?

The table reports median aggregate millions of operations per second on eight persistent worker threads. The final column compares 16 independent locks with one lock on exactly the same 16 tables. The interval gives the 10th and 90th percentiles of 18 paired measurements.

| Workload | One table, one lock | 16 tables, one lock | 16 tables, 16 locks | Paired ratio |
|---|---:|---:|---:|---:|
| Uniform, 80% reads and 20% updates | 13.65 | 12.80 | **42.33** | **3.21×** (2.60–3.58) |
| About 90% of calls on one key | 20.20 | 20.41 | 20.05 | 0.98× (0.84–1.12) |
| Insert 49,152 distinct keys from empty | 7.95 | 7.76 | **17.10** | **2.26×** (1.38–2.49) |

Ratios are computed within matched rounds before taking their median. Dividing the rounded throughput medians can give a different number. The single-table comparison also changes the probing and growth patterns. The two 16-table variants isolate the cost of making unrelated callers share one mutex.

| Workers | Uniform, 16 locks | Hot key, 16 locks | Growth, 16 locks |
|---:|---:|---:|---:|
| 1 | **48.96** | **82.85** | 16.01 |
| 2 | 36.89 | 27.16 | 16.32 |
| 4 | 38.53 | 27.26 | **17.63** |
| 8 | 42.33 | 20.05 | 17.10 |

For growth, the four-worker median led the measured configurations, but its paired ratio to one worker was only 1.05× with a wide 0.83–2.98× range. In the hot workload, more than 90% of calls went to one shard. Other locks could do little for those callers. Key modulo shard count is inexpensive to reason about, but aligned keys and regular strides can produce the same contention even when all keys are distinct.

The benchmark ran on a shared AMD EPYC 9V74 Linux host with nine available logical CPUs. I pinned each worker to a separate CPU and used persistent threads to keep startup outside the measurements. The 36 configurations comprised three implementations, four thread counts and three workloads. The 648 timed blocks covered 81,395,712 calls after two warmup rounds. Each implementation used the same M9 table and allocator objects. The harness checked outputs and the entire final mapping after every block. One growth block had enough scheduling skew that a worker finished before another started. It remains in the results. The full distributions and controls are in bench11/README.md, with raw samples in bench11/results.json.

## Why response order is insufficient

A real example comes from history 120 in evidence/histories.json, using zero-based batch numbers. Three clients shared one table. The numbers below mark observations before and after each call. They give the event order. They carry no timing information.

| Key 1 operation | Invoked | Returned | Result |
|---|---:|---:|---|
| Client C writes 1,306 | 0 | 10 | Success |
| Client A writes 1,300 | 4 | 5 | Success |
| Client A reads | 6 | 7 | 1,300 |
| Client C reads | 13 | 14 | 1,300 |

The write of 1,306 returned last among the two writes. Sorting by response time would put it after the write of 1,300 and make the later read look wrong. A legal explanation places C's write first, A's write second, then both reads. C's first call was still in progress when A's write took effect. The history checker establishes that such an order exists. The observations do not reveal the exact instruction at which a native thread changed the table.

The offline viewer in Histories.html lets you inspect the actual intervals and replay one checked order per batch. The three final reads follow the worker joins. The viewer shows the three observed keys. Extra keys inserted during setup exercise growth and are checked by the Lean replay.

## What the certificate establishes

The main theorem is `CM.verified : CM.Certificate`. Startup either returns a complete map or unwinds every initialized mutex in reverse and releases any map allocation. After successful publication, the theorem covers an arbitrary finite number of calls, with no fixed limit on overlap or growth events.

1. **Sequential semantics.** The Lean relation for executing a shard requires an evaluation of the body extracted from C. It does not assume the postcondition. The M9 proof supplies a successful evaluation budget. A stability proof lifts it to every successful evaluation of the same body, including nested rehash loops.
2. **Lock ownership.** Each call has a fresh identifier. It progresses through invocation, acquisition, one abstract operation under the lock, release and response. Only a sole owner can change a shard. Other calls cannot alter a protected table. The proof also constructs simultaneous lock ownership on different shards and shows that their next operations commute under fixed allocation outcomes.
3. **Linearizability.** A hidden event records the operation's effect between its invocation and response. Projecting these events gives a sequential execution on a single abstract map. Removing hidden events preserves exactly the original public history. A pending call can have no effect yet or already have an effect awaiting its response. The argument applies to prefixes as well as completed histories.
4. **Growth and failure.** A single shard may replace both backing arrays while its mutex is held. No raw array pointer leaves the operation. A failed write preserves the logical map and every other shard. The generic abstract map allows a failed put that changes nothing. The separate implementation theorem restricts failure to key zero or required growth blocked by a size limit or allocation denial. A denied second allocation can advance accounting while preserving every old word.
5. **Progress.** Each nonquiescent reachable state admits an internal step. With no new invocations, every step reduces a finite amount of work by one. A newly invoked call has four internal phases left. This excludes a deadlocked state in the model. It does not guarantee OS fairness, time bounds or starvation freedom under continuing arrivals.
6. **Teardown.** All calls must have returned, including waiters and unlocked calls still awaiting their response. Under that caller obligation, reverse teardown runs the extracted destroy operation for every shard. Every array owner ends empty with balanced accounting, each mutex is released once and the final release is the map itself.

## Independent checks

| Evidence | Outcome |
|---|---|
| Main Lean bundle | 8 inherited and 42 new declarations audited. Only propext, Quot.sound and Classical.choice occurred. |
| Native stress | 266,389 calls checked for correct lock selection in the instrumented run. All 420 created threads joined, 3,604 array allocations and 398 map allocations were released, and 33,912 initialized mutexes were destroyed. |
| Failure injection | A denied map allocation, every mutex initialization failure position from 1 to 256, and first and second growth allocation denials on four simultaneously growing shards. All four shards then retried successfully. |
| Recorded calls | 128 production histories with 12 operations each. 125 had overlapping intervals and 25 had three-way overlap. A bounded search found a legal order for each. Five impossible controls failed. |
| Independent Lean replay | The checker consumed the recorded order as data, replayed 2,240 setup writes and 1,536 observed operations, and rejected nine altered inputs. Its soundness theorem connects an accepted order to a permutation, real-time precedence and the sequential map specification. |
| Sanitizers | Production and instrumented paths passed ordinary, address plus undefined-behavior, and thread sanitizer runs. Each of the six builds checked 128 batches. LeakSanitizer was disabled on this traced host. The resource tracker independently paired acquisitions with releases. |
| Adverse cases | Nine Lean model checks include an impossible stale read, duplicate reply, early destruction, conflicting ownership, rollback, release order and positive controls. The CLI rejected 56 altered files or bundles and accepted both originals. A hash mismatch establishes drift, without proving a defect in an edited program. |
| Clean replay | 46 inherited unit tests passed. Both the M9 and M11 bundles reproduced byte for byte. The native example, history checker, stress and mutation suites passed, and the timing replay reconstructed all 36 configurations and the same executable. |

## What remains trusted

The C wrapper in runtime/cmap.c is pinned, compiled and exercised against the model. Lean verifies the extracted sequential worker semantics and the concurrent protocol. The correspondence of the wrapper's pthread calls, memory visibility and physical storage to that protocol remains a trust assumption. The C frontend and translation, compiler, linker, ABI, allocator, thread library and the integrity of the checked proof environment also matter.

I chose a fixed power-of-two shard count from 1 through 256, exclusive locking for reads and writes, private initialized output storage, and externally coordinated destruction. Callers must publish the handle safely, prevent cancellation and avoid nonlocal exits. Failure to initialize a mutex is recoverable. Unexpected lock, unlock or destroy errors abort. The interface offers no deletion, multi-key atomicity or references into the table.

## Recommended next experiment

**M12 should test batched operations under the same map contract.** The one-worker baseline is strong and each current get pays a full lock round trip. Group a caller's independent requests by shard, acquire one lock per group, preserve order within a key, and return each answer in its original slot. Define the batch as individually linearizable calls, with no promise of an atomic snapshot across shards. Keep the current implementation as the batch-size-one control.

Measure batch sizes 1, 4, 16 and 64 on the same uniform, skewed and growing traces. Include the cost of grouping and report tail latency alongside throughput. The key question is whether batching can beat the single-worker rate while preserving low latency for unrelated callers. The current benchmark gives no basis for claiming that it will.
