# CLean M16 · Incremental resizing

M16 distributes work on a new hash table across insertions. A reader uses one published table for the whole lookup. A writer prepares its successor privately while servicing updates on the current table. The eight-slot copy budget limits migration work per new key. Allocation, collision probes, OS scheduling and mutex contention can still produce long calls.

**Use this as an optional provider.** On our 16-shard growth workload the insert that switched tables became more than 100 times faster at the median. Calls taking at least 100 µs fell 71–77%. Insert throughput, p99.9 and allocated memory were all better with M15. Read [the measurements](M16-RESULTS.md) before choosing.

[Step through a resize](Migration.html) · [Explore the benchmarks](bench16/Performance.html) · [C source](runtime/incremental_map.c) · [C example](incremental_example.c) · [Lean certificate](core/IncrementalCertificate.lean)

## Build and run

From the unzipped directory on Linux x86-64 run

```sh
sha256sum --check --quiet SHA256SUMS
gcc -I. -std=c17 -O3 -pthread incremental_example.c runtime/incremental_map.c -o /tmp/clean-grow
/tmp/clean-grow
```

To use the exact archived object, replace the runtime source with the object. The demonstration checks key 15 before and after the root swap, verifies all 16 mappings and exercises collection under two guard lifetimes.

```sh
gcc -I. -std=c17 -O3 -pthread incremental_example.c evidence/incremental/incremental_map.o -o /tmp/clean-bound
/tmp/clean-bound
gcc -I. -std=c17 -O3 -pthread dispatch_example.c evidence/incremental/incremental_map.o \
    evidence/incremental/dispatch.o -o /tmp/clean-queued
/tmp/clean-queued
```

Include [incremental_map.h](incremental_map.h) and link only this provider for the scalar, guard and batch APIs. Add dispatch.o only when using the dispatcher. The earlier [M15 implementation](M15-README.md) is included for comparison. Never mix providers on the same handle. Ordinary C builds have no Lean runtime dependency.

## Operational contract

- Use a live map with 1 to 256 shards, a power of two. Check cm_create for NULL and publish the handle with synchronization. Use 64-bit unsigned keys and values on the supported ABI. Key zero is reserved. No deletion, slot reuse, reset or shrinking is supported.
- Use cm_get for single lookups or one cm_pin and cm_unpin pair around a short group of cm_lookup calls. One guard belongs to one owner and cannot be reused after release. Handle a failed pin explicitly, for example with cm_get. The bounded pin attempt examines at most 256 slots. The scalar fallback takes the shard mutex. A valid guarded lookup has no lock or retry. Every lookup observes its own root. A miss preserves the private initialized output word.
- Check the return value of cm_put. A new key can fail **earlier** than in M15 because a shard reserves its successor before the current table fills. A failed allocation leaves every mapping and the migration position unchanged. A retry can succeed. Overwrites require no allocation. Each fresh key in a batch has its own work budget. Batch groups retain M15's ordering and locking. They do not promise isolation from scalar reads.
- Run cm_collect explicitly when useful. It takes one shard lock at a time, freeing eligible retired generations under the [M15 epoch rules](M15-README.md). A stalled guard can delay retirement across shards. A partly prepared successor is still in use. It survives collection even if no further inserts arrive.
- Prevent thread cancellation and nonlocal exits through an operation or a held guard. For shutdown, stop new admissions, drain queues, wait for callers and collectors and release every guard. Then call cm_destroy exactly once. It releases any private allocation, the published chains and map storage. Do not use a destroyed handle.

## The schedule

Write the current capacity as c = 8q − 1. The next capacity is 16q − 1. The first successful insertion allocates and initializes 15 cells directly. For later writes let u denote the number of distinct keys in this shard **before** the write.

| Prior occupancy for a new key | Work |
|---|---|
| u < 2q | Insert directly into the current table. |
| 2q ≤ u < 3q | Reserve the successor when u = 2q. Commit the new key to the current table. Initialize up to 16 private cells starting at 16(u − 2q). |
| 3q ≤ u < 4q − 1 | Commit the new key in the current table. Mirror it into the successor if its old slot was already scanned. Then visit up to eight old slots starting at 8(u − 3q). Reinsert each occupied cell by its new home index and linear probing. |
| u = 4q − 1 | Scan the last seven old slots. Add the triggering key to the successor only. Attach the old root, publish the complete successor and retire the old root. |

The initialization and copy phases each span exactly q distinct insertions. Advancing only on new keys lets the writer derive both positions from u. There is no separate progress counter. An overwrite in an already copied slot updates both tables. An overwrite in an unscanned slot will be copied later. A new key can land in a previously scanned hole and needs the same mirror rule. All this work occurs under the shard mutex. No reader accesses the successor before publication.

The 31-to-63-slot [walkthrough](Migration.html) shows why mirroring matters. Keys 9–12 initialize the next table. Keys 13 and 14 copy through slot 15. The next insert occupies that former hole. An overwrite changes its value to 1500. Both changes reach the successor before key 16 publishes it. The nine displayed operations are checked against a native instrumented trace.

**Work bound.** A normal insertion initializes at most 16 cells or scans at most eight source slots. A scan can lead to eight destination searches plus at most one mirrored write. The cutover uses seven visits and one final insertion. An overwrite causes at most one extra destination search. Linear probing can traverse a large collision cluster. These bounds exclude the initial search in the source table, allocation, page faults and scheduler or lock delays.

## Verify and reproduce

The reference toolchain is Debian Clang 19.1.7 (3+b1), GCC 14.2, glibc, pthreads, GNU binutils, Python 3.12 and Lean 4.24.0 with Std on x86-64 Linux. Set CLANG and LEAN to absolute paths if necessary. Ensure the same Lean version runs in temporary directories. The full suite uses CPU affinity, linker wrapping, sanitizer runtimes and a 4 KiB page diagnostic. Archived throughput measurements used nine logical CPUs. Smoke tests can share CPUs.

```sh
python3 -B -u check16.py
python3 -B -u check16.py --full
```

The default check rebuilds the inherited release, specializes the publication proof, verifies the generated Lean, checks pinned object bytes and exercises 98 typed mutations. The full check adds the examples, schedule comparison, memory and concurrency tests, package mutations, recorded benchmark validation and fresh smoke trials. See the [clean replay](evidence/incremental-replay.txt). Earlier suites are available through check15.py and its predecessors.

```sh
python3 -B incremental.py verify projects/table --out /tmp/clean-m16-fresh
python3 -B incremental.py replay projects/table --out evidence/incremental
python3 -B incremental.py emit projects/table > /tmp/M16.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M16.lean
```

Use a fresh path for verify. The standalone [proof](evidence/incremental/Checked.lean) has 253 declaration audits. The [receipt](evidence/incremental/receipt.json) binds the toolchain, source files, generated schedule, declarations and native artifacts. Allowed axioms are propext, Classical.choice and Quot.sound. The pins identify this build. They cannot establish semantic correspondence by themselves.

### Proof structure

| Module | Contribution |
|---|---|
| [Typed extractor](core/incremental_extract.py) and [generated schedule](evidence/incremental/Schedule.lean) | Match inherited routines and check the new C control flow, record layouts, operators, pointer targets and memory orders. Extract arithmetic for the scale, initialization and copy ranges and mirroring predicate. |
| [Publication interface](core/IncrementalPublish.lean) | Accommodate an early reservation failure and a successful rebuild with a different collision layout. Recheck history and lifetime results under this interface. |
| [Bridge](core/IncrementalBridge.lean) and [plan](core/IncrementalPlan.lean) | Reuse M9's one-cell migration proofs. Prove the arithmetic, endpoints and per-step bounds. |
| [Prefix](core/IncrementalPrefix.lean) | Prove probe existence and uniqueness, preservation of the exact copied prefix through one cell or a chunk, and the two cases of writing behind or ahead of the cursor. |
| [State](core/IncrementalState.lean) | Track absent, partly initialized and searchable private storage. Prove the initialization boundary and mirror-plus-transfer step. |
| [Commit](core/IncrementalCommit.lean) | Prove that the final chunk produces a searchable successor containing exactly the old mappings. Insert the triggering key and prove the complete modeled write refines the publication interface, including unchanged state on failure. |
| [Certificate](core/IncrementalCertificate.lean) | Project the incremental machine onto the map history, connect guarded reader safety and show that private capacity is distinct from every current or previously released identity at teardown. |

M16 verifies the original M15 certificate separately. It then rechecks the same history, probe and epoch modules with the new publication interface in place of AtomicPublish.lean. The public failure rule permits earlier failure on a missing key. A successful migration must supply the map invariant and exact update relation. The incremental writer proof discharges these obligations. Per-shard capacity identifies allocations because growth is strict and the map never shrinks.

**Trust boundary.** The claims concern the Lean model. The Clang frontend and interpretation of its accepted statements, the mapping of native buffers and partial initialization to the model, correspondence between C atomic operations and ordered events, allocator, ABI, compiler, pthreads, guard ownership and shutdown discipline remain trusted. Native list manipulation, fallback and batch paths have tests and structural checks. There is no end-to-end machine-code proof, scheduling fairness guarantee or fixed latency bound.

## Supporting evidence

- [Stress tests](tests/incremental_stress.c) and [recorded trace](evidence/incremental-stress.json)
- [C schedule cases](tests/incremental_cases.c), [Lean comparison](tests/IncrementalCases.lean) and [6,912 rows](evidence/incremental-cases.txt)
- [Typed rejection results](evidence/incremental-extract.json) and [release integrity checks](evidence/incremental-mutations.json)
- [Benchmark methods, measurements and rerun commands](bench16/README.md)
