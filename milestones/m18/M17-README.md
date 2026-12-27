# CLean M17 · Segmented allocation for incremental resizing

M17 lets a concurrent map postpone its next resize, then acquire storage in blocks of at most 16 KiB. Readers keep searching a single published table. A writer can retry an allocation failure halfway through a resize without repeating earlier work. The code compiles as C17 and has no Lean runtime dependency.

**Keep M15 as the throughput default.** M17 is an option for maps that grow in bursts, retain unused capacity for long periods and have expensive pauses during large resizes. In the 16-shard test at 196,608 keys, M17 requested 8.41 MB after collection versus M16’s 25.18 MB. M17 gave up read throughput and had a higher insert p99. At a complete resize boundary, the memory gap effectively disappeared.

[Read the results](M17-RESULTS.md) · [Replay an allocation failure](Segments.html) · [Explore the measurements](bench17/Performance.html) · [Read the C implementation](runtime/segmented_map.c) · [Inspect the checked proof](evidence/segmented/Checked.lean)

## Run a small example

On x86-64 Linux, start in the extracted directory.

```sh
sha256sum --check --quiet SHA256SUMS
gcc -I. -std=c17 -Wall -Wextra -Werror -O3 -pthread \
    segmented_example.c runtime/segmented_map.c -o /tmp/clean-segments
/tmp/clean-segments
```

The [example](segmented_example.c) inserts into an already copied hole, overwrites key 993, checks its value on either side of publication and verifies all 1,024 entries. An older guard delays reclamation. Releasing it allows the collector to free the retired directory and both its segments even with a newer guard held.

To use the exact objects bound by the certificate, link the example or the existing queued client as follows.

```sh
gcc -I. -std=c17 -O3 -pthread segmented_example.c \
    evidence/segmented/segmented_map.o -o /tmp/clean-object
/tmp/clean-object
gcc -I. -std=c17 -O3 -pthread dispatch_example.c \
    evidence/segmented/segmented_map.o evidence/segmented/dispatch.o -o /tmp/clean-queue
/tmp/clean-queue
```

Include [segmented_map.h](segmented_map.h) and link one map provider. The [M15 API](epoch_map.h) and the [batch API](batch.h) are unchanged. The two comparison releases remain available in [M15-README.md](M15-README.md) and [M16-README.md](M16-README.md). The experimental CM_EARLY build belongs only to the benchmark.

## Caller responsibilities

- Create a map with a power of two from 1 to 256 shards. Check for NULL. Share the initialized handle using synchronization. Use nonzero 64-bit keys, any 64-bit value and valid private output storage. The map supports insertion, replacement and lookup. It never deletes, reuses a key slot or shrinks.
- Use cm_get for an individual lookup. It attempts a temporary pin and falls back to the shard lock if the 256-slot scan fails. For a group of lookups, check cm_pin for NULL, use cm_lookup and release once with cm_unpin. A guard has one owner. A lookup loads its own root, so a guard does not provide a snapshot across calls. A miss leaves the caller’s initialized output unchanged.
- Check each cm_put result. A fresh key can require memory before publication. Failure leaves the key absent and the existing private prefix intact. An overwrite never allocates or moves the cursor. Each fresh key in a batch can advance the schedule once. Batch locking does not give transactional isolation from scalar readers.
- Call cm_collect to reclaim eligible retired tables. It takes one shard lock at a time and counts tables, even when each comprises many allocations. A stalled guard can delay reclamation on other shards. Collection preserves the unpublished successor. If growth stops, that memory can remain live indefinitely.
- Keep the map and its guards alive across operations. Prevent thread cancellation and nonlocal exits through operations and guard lifetimes. Stop admissions, drain queues, finish calls and collection, and release all guards before a single exclusive cm_destroy. It frees unfinished work, published and retired chains and map storage.

## How the writer works

The first successful insertion creates a 15-cell generation. For later generations write the current capacity as `c = 8q − 1`. The new capacity is `2c + 1`. Define `r = ceil(q/4)` and let `u` be the shard's committed distinct key count before this insertion. The copy and initialization phases each take exactly r successful new keys. The start approaches 43.75% occupancy for large generations.

| Prior count for a fresh key | Writer holding the shard lock |
|---|---|
| u < 4q − 2r | Insert into the current table. |
| 4q − 2r ≤ u < 4q − r | Create the directory at the first step. Attach a new segment when the next cell index is a multiple of 1,024. Initialize up to 64 cells, then commit to the current table. |
| 4q − r ≤ u < 4q − 1 | Commit to the current table. If the slot was already scanned, also write to the private table. Then scan up to 32 old slots, rehashing occupied cells. |
| u = 4q − 1 | Scan the remaining slots (at most 31). Add this key only to the complete successor, publish it, advance the epoch and tag the retired root. |

During transfer, both an overwrite and an insertion into an already scanned hole must reach the private copy. A writer derives its cursor from the committed count. A failed allocation cannot advance it. The directory stores the length of its attached prefix so even partially initialized generations can be destroyed safely. A new directory is discarded if its first segment fails. A later refusal leaves earlier segments attached for a retry.

**Work and memory bounds.** A separate linear probe precedes the update. Migration then initializes at most 64 cells or visits at most 32 old slots. Up to 33 destination searches can result, including mirroring. The bounds do not limit the length of each search, time waiting for a lock or allocation latency.

For a generation of capacity c with z initialized cells, the directory requires `32 + 8 ceil(c/1024)` bytes. Attached storage requires `16 min(c, 1024 ceil(z/1024))` bytes. The difference between attached and initialized cell storage stays below 16 KiB. The directory is allocated in one request and grows with capacity. Map storage adds `16512 + 128 × shards` bytes. These formulas count requested bytes and omit allocator metadata and rounding.

## Verify the release

The reference toolchain is Debian Clang 19.1.7 (3+b1), GCC 14.2, glibc 2.41, GNU binutils, pthreads, Python 3.12 and Lean 4.24.0 with Std. Set CLANG and LEAN to executable paths if necessary. Ensure the correct Lean version is available in temporary directories. The full suite needs GNU linker wrapping, sanitizers and at least two logical CPUs for the benchmark smoke tests. New full measurements need nine.

```sh
python3 -B -u check17.py
python3 -B -u check17.py --full
```

The default rebuilds the inherited chain, checks the release pins and replays the M17 evidence and Clang mutation tests. The full run also tests both example builds and the dispatcher, compares C and Lean schedule traces, injects failures, checks concurrency, runs sanitizers, tests release integrity and validates both archived measurement sets against their raw data. It runs fresh smoke trials without requiring timings to match. See the [clean replay log](evidence/segmented-replay.txt) and [benchmark instructions](bench17/README.md).

```sh
python3 -B segmented.py verify projects/table --out /tmp/clean-m17-fresh
python3 -B segmented.py replay projects/table --out evidence/segmented
python3 -B segmented.py emit projects/table > /tmp/M17.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M17.lean
```

Use a new destination for verify. The [receipt](evidence/segmented/receipt.json) binds the toolchain, sources, generated schedule, audits and object files. The command checks 275 declarations against an allowlist of propext, Classical.choice and Quot.sound. Run check16.py for the previous release suite.

## What Lean checks

1. The [typed checker](core/segmented_extract.py) examines 25 C functions, including directory addressing, allocation, failure cleanup, probe and transfer loops, guard handling and all disposal sites. It emits [13 definitions](evidence/segmented/Schedule.lean). The [plan](core/SegmentedPlan.lean) proves the schedule completes before publication, including the smallest generations, with bounded work and safe arithmetic.
2. The [state proof](core/SegmentedState.lean) uses the [prefix invariant](core/IncrementalPrefix.lean) to maintain the exact contents of scanned slots under new keys and overwrites. The [commit proof](core/SegmentedCommit.lean) proves that the transition implements the public update relation. The [certificate](core/SegmentedCertificate.lean) projects the private machine to the guarded history and epoch model, including failed insertions.
3. The [storage proof](core/SegmentedStorage.lean) checks unique in-bounds addresses, refinement of a segmented write to a logical buffer update, single-segment slice coverage, allocation and release identities, partial teardown, byte accounting and a live storage upper bound. The inherited Epoch.cost is a reference weight for contiguous storage. Inc.footprint and Inc.requested account for actual segmented requests in the model.
4. The [native stress test](tests/segmented_stress.c) and [driver](tests/segmented_stress.py) exercise failures and interleavings outside the symbolic model. The 11-step viewer embeds the same instrumented C trace. The suite compares that trace and all test evidence at replay.

**Trust boundary.** Lean checks the mathematical model. The Clang frontend and interpretation of accepted statements, correspondence between native memory and the modeled arrays and ownership, mapping of C atomic events to the modeled ordering, compiler, ABI, allocator, pthreads and caller discipline remain trusted. Tests also cover list manipulation, the guard fallback, batches and dispatch. No claim covers arbitrary C, the correctness of the compiler, wait-free writes or a wall-clock deadline.
