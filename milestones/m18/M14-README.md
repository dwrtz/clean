# CLean M14 · Lock-free scalar reads

A lookup captures one table pointer and follows a bounded probe sequence. It acquires no mutex, writes no shared metadata and never retries on resize. The caller still writes the answer to a private output word. A writer locks one shard. Growth publishes a fully built table and leaves the previous one available to older readers.

[Results](M14-RESULTS.md) · [Resize simulator](Reader.html) · [Performance explorer](Performance.html) · [API](atomic_map.h) · [C source](runtime/atomic_map.c) · [Lean certificate](core/AtomicCertificate.lean)

## Build and run

From the extracted directory on Linux x86-64, run

```sh
sha256sum --check --quiet SHA256SUMS
gcc -I. -std=c17 -O3 -pthread atomic_example.c runtime/atomic_map.c -o /tmp/clean-reader
/tmp/clean-reader
```

The [example](atomic_example.c) exercises a collision cluster, concurrent overwrites, growth, 200,000 scalar reads and collection after joining the reader. It checks both the old and new keys. The stress suite forces particular overlaps. The simpler example leaves scheduling to the operating system.

To link the Clang object bound to the proof, or use the M13 dispatcher with this provider, run

```sh
gcc -I. -std=c17 -O3 -pthread atomic_example.c evidence/atomic/atomic_map.o -o /tmp/clean-bound
/tmp/clean-bound
gcc -I. -std=c17 -O3 -pthread dispatch_example.c evidence/atomic/atomic_map.o \
    evidence/atomic/dispatch.o -o /tmp/clean-queued
/tmp/clean-queued
```

M14 is an alternative provider of the [scalar](cmap.h) and [batch](batch.h) symbols. Build a program with exactly one provider. Linking M14 requires no separate batch.o, cmap.o, unit.o or allocator.o. Include [dispatch.h](dispatch.h) and link dispatch.o only for the M13 policy functions. Use [the earlier release](M13-README.md) to build with the original mutex-based provider. No native build requires Lean at runtime.

## API and ownership

```c
#include "atomic_map.h"

CMap *cm_create(size_t shards);
bool cm_get(CMap *map, size_t key, size_t *out);
bool cm_put(CMap *map, size_t key, size_t value);
size_t cm_collect(CMap *map);
void cm_destroy(CMap *map);
```

1. Choose 1–256 shards, a power of two. A null result signals invalid width, allocation failure or startup failure. Publish the handle to other threads with synchronization. Use a single provider for its entire lifetime.
2. Use a live handle, unsigned 64-bit keys and values and a private, initialized output word disjoint from map storage. On a miss the output stays unchanged. Key zero always misses and cannot be inserted. Value zero is valid. The map supports insertion and replacement. It has no deletion, slot reuse or shrinking.
3. Scalar cm_get is the lock-free entry point. Scalar puts and M12 batch groups still serialize by shard. A scalar read may observe an intermediate update within a batch. Result positions, same-shard order, continuation on individual failure and the [M13 timing policy](M13-README.md) remain available. A batch is not a transaction.
4. **Before collection or destruction, prevent new admissions and wait for every current user to return.** Include readers that may be paused, callers waiting for a lock and in-flight dispatch work. Drain queued work before final shutdown. A writer taking all the locks cannot exclude lock-free readers. There is no internal active-reader counter.
5. Call cm_collect optionally during that quiet interval. It frees all superseded generations, returns their count and preserves every active mapping. Calling it again without further growth returns zero. Resume users only with a synchronized handoff. cm_destroy frees both active and retired storage and invalidates the handle. Both functions accept NULL. Never resume a destroyed map.

Prevent thread cancellation and nonlocal exits during operations. Unexpected mutex lock, unlock or destroy errors abort. Keep storage opaque. The implementation rejects unsupported ABIs at compile time and requires always-lock-free 64-bit unsigned-long and pointer atomics.

## Publication protocol

Each shard has a separate cache line for its root and another for its writer mutex and count. A generation consists of a 16-byte header and 16-byte cells containing atomic key and value words. Capacities follow 15, 31, 63, 127 and so on. The table stays at most half full. A single allocation holds an entire generation.

| Operation | Reader-visible effect |
|---|---|
| Insert without growth | Store the value while its slot is private. The sequentially consistent key store publishes the occupied cell. |
| Replace | One sequentially consistent value store. The existing key stays put. |
| Grow | Under the writer lock, build a private generation, rehash every key, add the new entry and publish the root with one sequentially consistent store. The old generation freezes permanently. |
| Allocation failure | The active generation, its links and its visible mappings remain unchanged. |
| Read | Load the root once, then load keys until finding the target or an empty slot. Load the value only on a hit. The reader uses sequentially consistent atomic loads for each of these steps. |

The relaxed operations in the writer are confined to unpublished initialization, setting a value before key publication, or accesses by the exclusive writer. Key publication orders the initial value before a reader that observes the key. Root publication orders the capacity and built table before a reader that observes that pointer. A superseded generation receives no further data writes. Clearing an older link during collection requires external quiescence. The mapping from this C protocol to the sequence of observations used in Lean is a trust assumption.

### Why a delayed reply can still be correct

Start the [simulator](Reader.html) on key 44. The reader captures generation A. A writer changes key 44 from 440 to 441, publishes B with a new key, then changes 44 to 442 in B. The reader resumes on A and returns 441. Its operation can be placed immediately before B was published. A fresh lookup returns 442.

The proof derives the placement from the observations. It uses the last load if the captured table is still current, or the final state of that generation just before the first replacement. Every earlier collision remains in its slot. A matching key is still there when its value is loaded. Other calls may have completed before this reader returns. The proof inserts a hidden read event at the derived position while preserving the visible invocation and response order of all calls.

### Cost of retention

Per nonempty shard, the sum of capacities of all published generations is strictly below twice the current capacity. The same strict inequality holds for requested generation bytes including headers. A private generation under construction temporarily adds its own allocation before publication. The bound at that peak uses the new generation as the reference. It excludes map metadata, allocator overhead and fragmentation. Overwriting a key does not allocate a new generation. The [memory measurements](bench14/GROWTH.md) include initial growth, repeated collection, reuse, further growth and teardown.

## Verify

The reference environment used x86-64 Linux, Debian Clang 19.1.7 (3+b1), GCC 14.2, glibc, pthreads, GNU binutils, Python 3.12 and Lean 4.24.0 with Std. The Python standard library suffices. Set CLANG and LEAN to absolute paths if needed. Configure the Lean version in the environment so it is also active in temporary directories. Full testing needs CPU affinity, GNU linker wrapping, objdump and sanitizer runtimes. Replicating all timed widths requires nine available logical CPUs.

```sh
python3 -B -u check14.py
python3 -B -u check14.py --full
```

The first command verifies pinned inputs, runs inherited unit tests, rebuilds the proof chain, checks all M14 artifact bytes and tests the reader extractor against changed C implementations. The full command adds the native example, the twenty simulator outcomes in C and Lean, sanitizer and paused-thread tests, release mutations, benchmark replay, timing smoke tests and memory tracking. See [the clean replay](evidence/atomic-replay.txt). Historical suites remain available through check13.py, check12.py and check11.py.

```sh
python3 -B atomic.py verify projects/table --out /tmp/clean-m14-fresh
python3 -B atomic.py replay projects/table --out evidence/atomic
python3 -B atomic.py emit projects/table > /tmp/M14.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M14.lean
```

Use a new output directory for verify. The [receipt](evidence/atomic/receipt.json) binds the source, prior release, toolchain, generated code, proof audits and objects. Exact hashes depend on the toolchain. Matching a pin is an integrity check. A new authority requires a separate review. M14-Read.lean is the standalone [assembled proof](evidence/atomic/Checked.lean). Its 178 declaration audits include 56 for M14. The allowed axioms are propext, Quot.sound and Classical.choice.

## Proof map

| Module | What it checks |
|---|---|
| [Typed extraction](core/atomic_extract.py) and [generated reader](evidence/atomic/Reader.lean) | Match the Clang 19 AST for routing, cm_get and read_slot. Translate the loop to observations of the selected generation. Prove routing agrees with modulo and the generated loop agrees with the mathematical probe. |
| [AtomicProbe](core/AtomicProbe.lean) | Earlier collisions persist. Indexing and increment are safe. An arbitrarily changing sequence of valid frames cannot exhaust the probe budget. The terminal hit or miss satisfies the sequential lookup specification. |
| [AtomicPublish](core/AtomicPublish.lean) | Prove legal writes exist. Distinguish rejection, direct stores and growth. Reuse M9's checked insertion and migration results. Prove each modeled commit preserves map invariants, key stability at unchanged capacity and sequential behavior. |
| [AtomicRead](core/AtomicRead.lean) | Derive valid observation frames from the sequence of shard commits. Freeze a reader's generation at its last active state. Locate the read between its root and terminal observations. |
| [AtomicOrder](core/AtomicOrder.lean) and [AtomicHistory](core/AtomicHistory.lean) | Construct a serial witness for each admitted finite history, including pending calls. A response need not come back in commit order. |
| [AtomicLifetime](core/AtomicLifetime.lean) | Check the allocation guard, capacity and byte bounds, allocation identities, protection during active calls, repeated collection and exact release at closure. The active count is a proof device. |
| [AtomicCertificate](core/AtomicCertificate.lean) | Connect the extracted reader to the history proof and a compatible physical chain through intervening writes. LF.World.progress bounds the reader's own loads. LF.World.verified establishes linearizability of the completed read and retention of its captured storage in the model. |

**What remains trusted.** The frontend and its interpretation of Clang nodes, C memory model correspondence, compiler, ABI, allocator, mutexes, caller lifetime discipline and native writer implementation remain outside the kernel proof. The new physical writer uses one allocation and interleaved cells. Its correspondence to the modeled store and M9 migration is checked through review, pins and tests. The historical M12/M13 proofs pertain to their original backend. Compatibility tests exercise the replacement backend. There is no proof of arbitrary C, generated machine code, scheduling fairness or maximum wall-clock latency.
