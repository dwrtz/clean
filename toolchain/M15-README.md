# CLean M15 · Online reclamation

A C map that lets readers keep running during growth and collection. It retains M14's bounded lookup loop and adds a choice of guard lifetimes. During growth with seven readers, one guard per 64 lookups preserved about 91% of M14's read throughput and reduced median peak requested bytes by 43–44%. Pinning on each lookup was more expensive. See [results and limitations](M15-RESULTS.md).

[Try the guard timelines](Guards.html) · [Compare the two benchmark runs](bench15/Performance.html) · [C API](epoch_map.h) · [Implementation](runtime/epoch_map.c) · [Lean certificate](core/EpochCertificate.lean)

## Run the C example

From the extracted archive on x86-64 Linux, run

```sh
sha256sum --check --quiet SHA256SUMS
gcc -std=c17 -O3 -pthread -I. epoch_example.c runtime/epoch_map.c -o /tmp/clean-epoch
/tmp/clean-epoch
```

The [example](epoch_example.c) shows an early guard preventing reclamation, a later guard remaining active while the old table is freed and a second resize. Check [the expected output](evidence/epoch-demo.txt). To use the exact release object or test the M13 dispatcher, run

```sh
gcc -std=c17 -O3 -pthread -I. epoch_example.c evidence/epoch/epoch_map.o -o /tmp/clean-bound
/tmp/clean-bound
gcc -std=c17 -O3 -pthread -I. dispatch_example.c evidence/epoch/epoch_map.o \
    evidence/epoch/dispatch.o -o /tmp/clean-queued
/tmp/clean-queued
```

Choose one provider for the entire process. Link the M15 object alone for the scalar and batch APIs. Add dispatch.o only when using the dispatcher. There is no Lean runtime dependency. The [M14 provider](M14-README.md) remains available for clients that can guarantee quiet intervals before collection. Its collection contract is different.

## Use the guard API

```c
#include "epoch_map.h"

/* keys, words and found are separate arrays of at least n elements.
   words is initialized with a fallback value for each miss. */
void read_group(CMap *m, const size_t *keys, size_t *words, bool *found, size_t n)
{
    CMGuard *g = cm_pin(m);
    for (size_t i = 0; i < n; ++i)
        found[i] = g ? cm_lookup(g,keys[i],words+i)
                     : cm_get(m,keys[i],words+i);
    cm_unpin(g);
}
```

1. Create a live map with cm_create. Choose a power of two from 1 to 256 shards. Check for NULL and publish the handle with synchronization. Do not allow thread cancellation or nonlocal exits during calls or while holding a guard.
2. For independent calls use cm_get and cm_put as before. A miss leaves the caller's private initialized output unchanged. Key zero always misses and cannot be inserted. Value zero is valid. The model permits insertion and replacement. Deletion, shrinking and slot reuse are outside this implementation.
3. For a ready group of lookups, acquire one guard with cm_pin. Use a single owner and release it exactly once with cm_unpin. Never use a released guard, including through a saved alias. Never hold one across an unbounded wait. There is no timeout that revokes a guard. Passing NULL to cm_unpin is safe.
4. A guard keeps memory safe. Each cm_lookup observes a root afresh and can see newer writes. A sequence of reads has no shared snapshot. The [grouped request API](batch.h) still serializes each batch group under the shard mutex. Scalar lookups can observe intermediate writes.
5. Schedule cm_collect explicitly from an application thread during ordinary service. Each invocation visits every shard, locks one at a time, samples guards if there is a backlog and frees eligible nodes before unlocking. Multiple collectors are allowed. The return value counts generations freed by this call. Zero can mean that an old guard still protects the backlog. Another pass may be necessary after release.
6. For shutdown stop admitting work, drain queues, join or synchronize every user including collectors and release all guards. Then call cm_destroy exactly once. This frees the remaining chains and the map. Both cm_collect and cm_destroy accept NULL. A sweep cannot tell you whether destruction is safe.

**Progress.** cm_pin makes one pass of at most 256 strong compare-and-exchange attempts starting from a thread-local hint. It returns NULL on failure, including when a moving set of owners leaves no opening at the times sampled. cm_get falls back to a locked read in that case. With a valid guard, cm_lookup takes no lock, writes no shared metadata and makes at most one bounded probe of the captured table. A lock-free reader path does not imply a lock-free collector, writer or fallback. A stopped guard owner can delay frees across all shards. No fairness or wall-clock bound is assumed.

## How the protocol works

The map starts at epoch 1. Zero is reserved for idle guard slots. Sequentially consistent atomics order the guard operations, epoch samples and increments, root publications and guarded loads. Each slot is on its own 64-byte cache line.

| Actor | Sequence |
|---|---|
| Reader | Sample the clock. Change a free slot from zero to the sample. Only after success, load the root for each lookup. Clear the slot after the final table access. |
| Writer | Hold the shard mutex. On replacement, initialize a private generation, migrate entries and publish its root. Increment the global clock and tag the old generation with the pre-increment value. Release the mutex. A first allocation has no table to retire. |
| Collector | Hold the same shard mutex. Read all 256 slots separately, ignoring zero. Use SIZE_MAX for an empty set. Unlink and free each retired table with a tag strictly below the observed minimum. Leave the current root untouched. |

The key case is a reader paused between a clock load and its announcement. If the collector already sampled its slot before that reader announced, the replacement root was published even earlier. The reader can only capture that root or a later one. If a reader captured the old root and is still using it, its slot was installed before replacement. Its sample cannot be newer than the retirement tag. The collector must retain the table. **Equality blocks reclamation.** A scan does not need an atomic snapshot of all slots.

Other memory orders are confined to private initialization, the value before key publication and accesses under writer exclusion. A reader never follows the older link or inspects a retirement tag. All frees and list changes on a live map happen under the shard mutex.

## Rebuild and verify

The release environment used x86-64 Linux, Debian Clang 19.1.7 (3+b1), GCC 14.2, pthreads, GNU binutils, Python 3.12 and Lean 4.24.0 with Std. Set CLANG and LEAN to absolute executable paths if required. Temporary directories must see the same Lean version. Full tests require the sanitizer runtimes, GNU linker wrapping and CPU affinity. The benchmark replay permits two or more logical CPUs. Fresh full timed sweeps use nine.

```sh
python3 -B -u check15.py
python3 -B -u check15.py --full
```

The first command validates the release pins, runs inherited unit tests, reconstructs the prior proof chain from sources, rechecks the M15 certificate, compares all bound artifacts and checks the typed frontend against altered C programs. The full command adds the runnable examples, 448 native and Lean decisions, sanitizer and concurrency tests, release mutations, both archived measurements and fresh benchmark smoke tests. See the [replay log](evidence/epoch-replay.txt) and [benchmark methodology](bench15/README.md).

```sh
python3 -B epoch.py verify projects/table --out /tmp/clean-m15-fresh
python3 -B epoch.py replay projects/table --out evidence/epoch
python3 -B epoch.py emit projects/table > /tmp/Epoch.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/Epoch.lean
```

Use a fresh output path for verify. The [release receipt](evidence/epoch/receipt.json) records the toolchain, object and input hashes, generated definitions and 213 named declaration audits. Only propext, Quot.sound and Classical.choice are allowed. The standalone [assembled Lean file](evidence/epoch/Checked.lean) includes the earlier proofs. Pins identify the reviewed build and do not establish semantic correctness by themselves.

## What the proof covers

| Source | Role |
|---|---|
| [Clang profile](core/epoch_extract.py) and [generated rules](evidence/epoch/Scan.lean) | Check typed shapes for pinning, release, lookup, fallback, publication and collection. Match unchanged reader and writer logic to M14. Translate the minimum calculation and strict release test over sampled stamps. |
| [EpochClock](core/EpochClock.lean) | Reconcile the 24-byte header with the allocation guard. Bound successful publications at 56 per shard. Charge at most one clock bump to each noninitial publication. The 64-bit epoch cannot wrap. |
| [EpochLease](core/EpochLease.lean) | Model slots changing only through zero. A valid guard retains its stamp throughout the read. Prove the minimum test pointwise over all 256 separately timed observations. Cover delayed announcements and the root-before-increment window. |
| [EpochLedger](core/EpochLedger.lean) | Follow one shard through writes and any number of online sweeps. Prove which nodes are kept or freed, preservation of allocation identities, the cumulative byte formula and the condition for draining a backlog even with busy slots. |
| [EpochCertificate](core/EpochCertificate.lean) | Combine M14's read refinement and public history with M15 lifetime accounting. For any modeled cut through the final observation the captured nonempty table is live exactly once and absent from the release list. Final exclusive teardown accounts for every published generation. |

The proof models an ordered sequence of atomic observations and commits. It allows concurrent slot changes during scans. It assumes a successful claim remains owned until the final access, each bump is charged to a distinct replacement, the same shard lock excludes publication during collection, and teardown is exclusive. The C frontend, correspondence of native C atomics to these events, native migration and list manipulation, fallback and batch integration, compiler, ABI, allocator and pthreads remain trusted. Hardware ordering and machine code are outside the Lean proof. M14's previous quiescent lifetime theorem applies to its own provider. M15 uses the new online lifetime argument.

## Evidence to inspect

- [Forced interleavings and allocation accounting](tests/epoch_stress.c) and [observed results](evidence/epoch-stress.json)
- [Guard combinations in C](tests/epoch_cases.c), [Lean comparison](tests/EpochCases.lean) and [per-pass results](evidence/epoch-cases.txt)
- [Typed mutation test](tests/epoch_extract.py) and [rejections](evidence/epoch-extract.json)
- [Release integrity tests](tests/epoch_mutations.py) and [rejections](evidence/epoch-mutations.json)
- [Benchmark A](bench15/run1.json), [benchmark B](bench15/run2.json) and [replay harness](bench15/run.py)
