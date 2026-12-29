# File sharing on uneven trees

**Keep the previous build.** The candidate helped when one directory held nearly all the work. It regressed on all three original process-harness directory searches. On the [tree holdout](pairs.csv) it won 46/96 pairs, with ratios of 0.985× for wall time and 0.940× for CPU time. The [single-file check](grep.csv) also voted KEEP at 0.974× wall and 0.958× CPU. The branch remains experimental.

## Original workloads

The candidate had a lower median than Blood on all entries in both runners. **Thirteen of the 32 entries missed 2×**. All thirteen were grep commands. The JSON executable was identical to the previous one.

| Round | Runner | Lower median than Blood | At least 2× | Geometric mean | Minimum |
| --- | --- | ---: | ---: | ---: | ---: |
| Always wait | [Process harness](eager/samples.csv) | 20/20 | 13/20 | 2.702× | 1.120× |
| Always wait | [bbench](eager/bbench/samples.jsonl) | 12/12 | 5/12 | 2.025× | 1.089× |
| Wait on large directories | [Process harness](samples.csv) | 20/20 | 14/20 | 2.556× | 1.018× |
| Wait on large directories | [bbench](bbench/samples.jsonl) | 12/12 | 5/12 | 1.921× | 1.177× |

In the second round, bbench classified six comparisons as faster and six as inconclusive. The smallest process-harness lead was `error_count` at 1.018×. The smallest bbench lead was the single-worker compiler search at 1.177×. In the same run, the published regex and JSON array tasks reached 2.467× and 3.755× in bbench.

The VM was noisy. During the [second process run](cpu.csv) CPU 2 recorded 3,341 steal ticks in 9,843 total ticks (33.9%), compared with 13.7% in the [first](eager/cpu.csv). CPU 2 recorded 25.9% steal during the second bbench run. Even the byte-identical cjq builds had a 0.755× ratio on the second array filter. Compare each candidate to its own contemporaneous baseline. The change in scores between rounds cannot establish a gain from the scheduling hint.

## Directory results with the revised scheduler

Wall medians are in milliseconds. Each ratio divides the comparison time by the candidate time. The CPU column uses the previous build’s CPU time divided by the candidate’s. A ratio above one favors the candidate.

| Workload | Previous | Candidate | Blood | vs previous | vs Blood | CPU ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 tiny files | 15.55 | 20.64 | 42.51 | 0.754× | 2.060× | 0.783× |
| Compiler, `pub fn` | 19.06 | 20.90 | 31.96 | 0.912× | 1.529× | 1.034× |
| Compiler, `VM_MAX_BYTES` | 13.79 | 15.99 | 22.94 | 0.862× | 1.435× | 0.954× |
| Mixed, count | 68.65 | 51.86 | 39.69 | 1.324× | 0.765× | 0.816× |
| Mixed, numbered | 36.64 | 34.73 | 45.80 | 1.055× | 1.319× | 1.082× |
| Skew, count | 29.48 | 17.82 | 23.61 | 1.655× | 1.325× | 0.661× |
| Skew, numbered | 19.64 | 9.25 | 11.57 | 2.122× | 1.250× | 0.734× |

Only the first three rows belong to the process suite. The two [mixed searches](mixed.csv) start above the compiler, the tiny-file tree and three large files. Blood won the mixed count. The two [synthetic searches](skew.csv) use a root containing 19 empty directories and one populated directory holding 768 files of about 64 KiB each. Both searches emit one row per file. No nested directory jobs are available in the populated directory.

[Separate instrumented runs](handoffs.csv) counted an average of 633.8 files taken by peers for the skewed count and 626.1 for numbered lines. The other five searches had zero file handoffs with the revised scheduler on this filesystem. The mixed count gain is consistent with distributing nested directories across workers. The synthetic speedup came at the cost of extra CPU time. Neither diagnostic changes the original 2× gate.

The next experiment should isolate the cost of finding file boundaries and copying input. On balanced trees, compare directory sharing alone against the previous walker and the candidate on a quieter host. Keep the uneven tree as a separate regression test. On one file, compare read and scan phases on the same input, including a no-match query and one with dense output.

## Measurement conditions

Both rounds use the [same previous release](https://github.com/dwrtz/clean/commit/f03062de43d0bc71312881de7f63d06545f99d42), source-built [Blood](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7), ripgrep and jq. The [binary hashes](host.txt) of the previous release, Blood and both reference tools match the [earlier Xeon experiment](../walk/host.txt). Both rounds here ran on the AMD EPYC 9V74 VM with nine logical CPUs available. Every timed invocation starts a fresh process and reads live inputs with warm OS page caches. No saved file list, index, input preprocessing or Blood search cache is used. GCC training uses the separate training corpus. Single-worker commands run on CPU 2. Parallel commands inherit the available mask.

[The process harness](../measure.c) runs two warmups and 16 balanced rounds, drains the output pipe and checks the output of every invocation. For directory searches the comparison sorts rows and preserves duplicates. [Blood bbench](../../bench.sh) uses three warmups, ten samples in ABBA order, task-specific output destinations and output parity checks. The two suites share some workloads. The per-workload gate uses unrounded ratios of medians. Counts of faster medians do not imply statistical significance.

The 96-pair tree and file checks use the [promotion policy](../../policy.c). Promotion requires at least 1.02× wall speedup, no increase in CPU time, a worst workload ratio of at least 0.85× and at least 53 wins. The checks aggregate per-workload medians of paired ratios. The same queries have been used in earlier rounds, so a passing result would still warrant a fresh independent check.

A separate [development pilot](simd.csv) changed the single-worker AVX-512 scanner from sixteen interleaved regions to eight. Both builds used the previous directory walker. Their [hashes](simd.sha256) distinguish them from the release binaries. The pilot won 55/96 pairs on CPU 5 with a 1.009× wall ratio and a 1.007× CPU ratio. It missed the 1.02× wall threshold, so the measured release retains sixteen regions.

## What changed

For unsorted parallel searches, both count and numbered modes now share a bounded queue of nested directories. In the [previous build](https://github.com/dwrtz/clean/tree/f03062de43d0bc71312881de7f63d06545f99d42/examples/blood), only numbered searches shared that queue. The walker uses link counts to order up to 256 initial jobs. It also checks whether one of those directories has a reported size of at least 16 KiB. A directory read with less than one full `struct dirent64` of spare capacity provides a second hint during traversal. If neither hint fires, idle workers can finish once they exhaust the directory jobs. Both hints affect scheduling only. Workers that already returned stay retired.

After either hint, idle workers wait while another live worker might publish more files. An idle worker signals availability by incrementing the waiter count under the mutex. A file owner can keep scanning inline until it sees demand. It then records offsets and lengths for remaining regular files in the current directory batch. Above four files it makes the remaining interval available to peers. Owners claim up to four entries from the front and helpers claim up to four from the back of the largest available interval. Helpers take complete, NUL-terminated private paths before unlocking. They never use another worker’s directory descriptor. File I/O happens outside the lock.

Each worker has four private path slots. A parallel directory frame adds space for 819 offset-length pairs to the existing 16 KiB directory buffer. The owner withdraws its offer before refilling or releasing the buffer, including on failure. Workers stage results until all reads succeed. The last active worker wakes sleepers on exit. This assumes stable files, path names and directory contents during a search.

The [first prototype](eager/variant.diff) kept idle workers available on every wide tree. The [diagnostic counts](eager/handoffs.csv) show why that was expensive. On average, helpers took 18.6 files on the compiler search for `pub fn`, compared with 644 of 768 on the skewed count. On the [first tree holdout](eager/pairs.csv), the wall ratio was 1.017×, the CPU ratio was 0.785× and the prototype won 51 of 96 pairs. The policy kept the previous build. Apply the patch to this revision’s `tree.h` in a separate checkout to reconstruct the prototype.

## Where the time went

[The profiler](../profile.sh) instruments a temporary copy of the previous walker and times the calls with a monotonic clock. Each single-worker query ran twice to warm up and nine times for measurement on CPU 6. All 33 outputs matched ripgrep after sorting. Fractions are medians of the individual runs. File access includes open, openat, read, close and getdents64. Formatting time is removed from the scanner’s time to avoid double counting.

| Input | Bytes per run | Read calls | File access | Read alone |
| --- | ---: | ---: | ---: | ---: |
| Compiler, `pub fn` | 103,357,273 | 6,899 | 71.0% | 52.1% |
| Compiler, `VM_MAX_BYTES` | 103,357,273 | 6,899 | 84.5% | 66.6% |
| 10,000 tiny files | 281,058 | 20,000 | 92.8% | 31.7% |

[These times](profile.csv) include scheduling, clock overhead and time spent copying data. They measure elapsed time around input calls. They cannot separate kernel execution from descheduling. The tiny tree also required 10,100 openat calls, 10,101 closes and 202 directory reads. Each short nonempty read still needs an EOF check.

## Scope of verification

[Tree.lean](../../Tree.lean) bounds the Linux x86-64 leaf table, the stored 16-bit offsets and lengths, and the four private path slots. Under serialized claims, a drained batch of distinct file tokens contains each token exactly once. If all claims complete, the output preserves repeated rows up to permutation. Disjoint writes to an owner buffer preserve previously copied path bytes. The [project](../../project.clean) requires all six new theorems. These models assume successful locking, copying and completion. The native code, pthread scheduling, system calls and generated machine code remain outside those proofs.

The [fault tests](../../test-walk.c) exercise refill hints, exhausted intervals, copied paths after owner reuse and failed-owner withdrawal. The [directory tests](../../test-tree.sh) include long names across multiple batches, duplicate lines, missing final newlines, sorted output, descriptor limits and late rejection without partial output. An additional 100 runs on the compiler and synthetic trees matched sorted ripgrep output with CPU masks ranging from two through nine logical CPUs. The normal tests and the AddressSanitizer and UndefinedBehaviorSanitizer builds passed. Leak detection was disabled. CLean bootstrapped twice with matching evidence, objects and executables.

## Reproduction

Follow the [build instructions](../../README.md#reproduce) including `make upstream`. Build the [previous revision](https://github.com/dwrtz/clean/tree/f03062de43d0bc71312881de7f63d06545f99d42/examples/blood) with the same toolchain and training inputs. Put that build’s `cgrep`, `cjq` and `tree.h` into `build/incumbent`. From `examples/blood` run the following commands with ripgrep and jq on PATH.

```sh
export COMPARE_BEFORE="$PWD/build/incumbent" PIN_CPU=2 RIVALS=source
export BBENCH="$PWD/build/upstream/bbench"
make check sanitize
PIN_CPU=6 sh lab/profile.sh build/incumbent/tree.h
make compare-steal
make replay-steal
make require-target RESULTS=lab/steal
```

The fresh comparison writes `build/plain`, `build/walk` and two printed holdout directories. The profile goes to `build/steal/profile/profile.csv`. The replay uses the archived results and checks their manifests and binary identities. The last command tests every original workload separately and returns 1 on any missing 2× result.
