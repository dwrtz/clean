# CLean M10 | Verified fork-join parallelism

**The first concurrent CLean program passed.** The C worker clips each unsigned 64-bit input to a ceiling, writes it to a second array and counts how many values changed. Lean proves that every completed execution in the fork-join model agrees with one sequential call to the extracted C loop, even when the runtime can start only some of the requested workers.

**On 4,194,304 words, four workers were fastest.** The median was 1.53 ms, close to independent handwritten pthreads at 1.51 ms. The paired speedup over an optimized sequential C loop was 1.58×. The proof checker runs offline. No checks, locks, allocation or shared counters were added to the worker loop.

**The main limitation is the native launcher.** Its implementation is generated from a fixed, reviewed C template. The proof covers the extracted worker and an explicit model of the launcher. The correspondence between the template and the model remains a trust assumption. The CLI accepts one reviewed parallel application so far.

## Where parallelism pays

Each time below includes the entire call, including thread creation, reduction, joins and release. One worker means the calling thread alone. The sequential column uses a separate optimized implementation.

| Input words | Direct sequential | M10, 1 worker | M10, 2 | M10, 4 | M10, 8 | M10, 9 | Handwritten pthreads, 4 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4,096 | 2.00 µs | 2.62 µs | 41.36 µs | 85.18 µs | 265.87 µs | 354.29 µs | 90.43 µs |
| 262,144 | 137.38 µs | 180.18 µs | 148.56 µs | 136.49 µs | 300.55 µs | 328.46 µs | 159.11 µs |
| 4,194,304 | 2.438 ms | 2.947 ms | 2.312 ms | **1.533 ms** | 1.693 ms | 1.705 ms | 1.512 ms |

On the largest input M10 processed 64 MiB of useful input and output per call. Four workers achieved 43.79 GB/s of useful throughput, 1.98× the single-worker rate by paired timing. The paired speed ratio against handwritten pthreads was 0.98× with a 10th–90th percentile range of 0.91–1.23×. That spread makes the small median gap inconclusive. Speed ratios are medians of matched ratios, so they can differ from ratios of the displayed medians.

Two observations matter for deployment. First, the optimized sequential baseline beats M10's one-worker version at every measured size. These measurements combine differences in source, generated instructions and call overhead. Erasing the worker's annotation yielded byte-identical optimized code. Second, a 4,096-word input took about 16 times as long with two M10 workers as it did with one. Use the sequential path for small jobs. Four workers are a reasonable starting point for similar large jobs on this host. Three input sizes cannot establish a portable threshold.

The benchmark ran on a shared AMD EPYC 9V74 with nine available logical CPUs, Clang 19.1.7 at -O3 and LTO disabled. Each block restricted execution to a CPU mask matching the worker count. The scheduler chose actual placement. The test used the same inputs, checked every output and required every requested launch to succeed. It measured 33 configurations in 22 balanced rounds, totaling 726 blocks and 12,848 successful thread creations. A launch counter was present in both threaded baselines. See bench/README.md and bench/results.json in the archive for distributions, methodology and raw measurements.

## Why the failure path matters

Consider ten words, four workers including the caller, and values that all exceed the ceiling. The intended chunk lengths are 3, 3, 2 and 2. Suppose the first child starts and the next creation fails. The child owns indices 0 through 2. The caller starts at index 3 and processes all seven remaining words.

| Caller behavior after failure | Child count | Caller count | Sum |
|---|---:|---:|---:|
| Take the entire unstarted suffix | 3 | 7 | **10** |
| Take only the originally planned last chunk | 3 | 2 | 5 |
| Restart from index zero | 3 | 10 | 13 |

The last plan would also overlap the active child's writes. The table shows mathematical counts. Neither defective plan was executed as racy C. Lean checks the three counts in `FJ.BadSchedules.wrong_tail`. Other examples show why the scheduler must prevent work before launch, publication before the last write and release before every successful join.

## What Lean checks

The public theorem is `Project.parallel_clip_checked : Project.Clip.Certificate`. It quantifies over valid input and initial destination contents, every representable ceiling and worker request, allocation success or failure, every sequence of creation outcomes and all reachable histories. The parameter n is the number of words. For nonempty input let w be the requested width clamped to [1, n] and s the number of successfully launched children. The caller runs lane s.

| Obligation | Checked result |
|---|---|
| Actual worker | The C-derived guard and body take exactly n iterations. With n + 1 loop checks available, the worker returns the correct count and array. Every smaller evaluation budget fails. Each load, store and increment is defined in the model. |
| Ownership | Boundary i is i × floor(n / w) + min(i, n mod w). All boundaries and intermediate products fit. The successful prefix and caller suffix cover every destination word exactly once, with no overlap. |
| Interleavings | A work event executes the extracted iteration on a lane and updates a common destination. For any two enabled distinct lanes, doing their next steps in either order yields the same shared memory and private states. Every reachable prefix retains its completed writes. |
| Counts | Each completed slice contributes a difference of prefix counts. While joining, the sum equals the caller's suffix count plus exactly the joined prefix. It is bounded by n even while later children are active. |
| Storage | The allocation guard bounds (w − 1) × 48 bytes. Active children have live descriptor storage and unjoined handles. Only launched, completed children can be joined, in order. Closing requires the caller and all children to be done. No child remains live and no job storage remains allocated at close. |
| Progress | A closed execution exists. Every open history has a possible next event. Each modeled event increases a counter by one, bounded by n + 3s + 2. The bound counts useful work and control events. It excludes delays and OS scheduling. |
| Equivalence | A completed history has exactly n word steps. Every output word and the total agree with one sequential execution on the full input. Empty input returns zero and bypasses the scheduler. |

The worker is written as ordinary C17 with a contract comment. The manifest declares one shared read-only source, exclusive destination slices, the length, the scalar ceiling and a sum reduction. The checker validates the parsed loop footprint and binds the declarations to two locked statements. The parallel proof uses the generated worker's actual guard and step. It groups one iteration into a single event because no other worker can touch that destination word and the input is immutable. The source, native objects, contracts, proof and toolchain are recorded in evidence/clip/receipt.json.

## Verification record

| Check | Result |
|---|---|
| Lean audit | 28 declarations for the parallel bundle plus 15 negative examples. Dependencies were limited to the approved standard axioms propext, Quot.sound and Classical.choice. |
| Differential execution | 2,075 cases and 6,813 slices agreed across the direct oracle, IR interpreter, Lean execution of the split and worker, and native pthreads builds at -O0 and -O3. The comparison included offsets, values, counts and launch outcomes. |
| Native stress | 975 calls over 9,563,992 words. The tracker matched all 5,387 starts to joins and all 844 successful descriptor allocations to releases. |
| Injected failures | 17 metadata allocation denials and 378 thread creation denials, including 362 after at least one successful launch. The tests covered every failure position from 1 through 16. |
| Scheduling and sanitizers | 137 barrier starts and 137 cases allowing each child to finish before the next launch. AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer runs matched the checked traces. LeakSanitizer was disabled because the host traces threads. Allocation and release accounting covers launcher metadata. |
| Negative checks | 39 edited inputs or artifacts rejected and two controls accepted. Lean independently refuted eight defective worker claims and checked seven scheduler examples. A rejected edit by itself is weaker evidence than a proved counterexample. |
| Clean replay | 46 unit tests passed. Six bundles reproduced byte for byte, including the unchanged M9 hash table and four older fixtures. All 33 benchmark configurations passed smoke checks, and archived statistics were recomputed from the raw rows. |

## Boundary and next step

Callers must supply initialized disjoint storage, keep the source immutable and reserve the destination for the call. The worker, launcher and C caller share an x86-64 Linux ABI with eight-byte words and 48-byte job descriptors. A request of zero uses the caller alone. Prevent cancellation throughout the call. A failed allocation or launch is supported. An unexpected join error aborts the process and lies outside the normal-return proof.

The trusted components include the C frontend and translation, standard Lean kernel and reviewed declarations, launcher template, compiler and linker, allocator and pthreads runtime. The model relies on publication at launch and visibility after a successful join. It assumes a failed creation starts no thread and a successful join observes termination. See the POSIX manual entries for [pthread_create](https://www.man7.org/linux/man-pages/man3/pthread_create.3p.html) and [pthread_join](https://www.man7.org/linux/man-pages/man3/pthread_join.3p.html). Native tests exercise this boundary. The proof does not model every machine instruction, arbitrary pthread programs, weak-memory atomics, cancellation, scheduler fairness or external code that violates the ownership contract.

**Recommended M11 experiment.** Give each shard of the M9 hash table one mutex and one exclusive owner of its two arrays. Reuse the sequential table invariant inside a critical section. Prove that each lookup, insert, update and failed resize takes effect at one point between invocation and return, with no escaped references and destruction only after the last user exits. Compare one global lock with independent shards under uniform keys, hot keys and resize pressure. Use long-lived benchmark threads so creation overhead does not obscure contention.
