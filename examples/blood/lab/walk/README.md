# Starting work below a narrow root

The candidate improved the two mixed-root searches by **1.06× and 1.44×** over the previous CLean build. Blood still won both. The three original process-harness directory searches averaged 0.925× against the previous build, and the [separate holdout](pairs.csv) voted **KEEP**. This is an experimental change. The 2× goal remains open.

Cgrep now decides how to distribute work while reading the first batch of entries in each directory. The previous walker inspected the root, rewound it, and retained every file path before launching workers if fewer than 16 visible directories appeared there. A root containing one wide child could trigger a serial traversal of the entire tree.

The [new walker](../../tree.h) reads Linux directory records in 16 KiB batches, retries interruptions and rejects incomplete records. An unsorted parallel walk switches to subtree scheduling when the first batch in a directory contains at least 16 visible entries marked as directories. The walker scans that batch from memory, then continues reading the directory from its current position. It keeps jobs already collected and queues the remaining entries, including siblings in ancestor directories. Without a qualifying batch, workers share the original file list. A filesystem returning unknown types can miss the scheduling hint. The regular entry loop still resolves each unknown type with `fstatat`.

For numbered output the scheduler looks at up to 256 initial jobs. It gives higher priority to directories with more links, a proxy for child directories on this filesystem. Failed metadata lookups give a job zero weight and leave it in the work list. A link count cannot exclude a path. Single-worker, sorted and index walks bypass the new scheduling decisions.

## Work before worker launch

The [untimed diagnostic](../plan.c) stops after collecting the initial jobs. The path column sums the lengths of the stored path strings including their NULs. It excludes the file structures and worker allocations. The descriptor column counts retained directory descriptors only. These figures are neither peak memory nor total file opens.

| Search root | Version | File jobs | Directory jobs | Path bytes | Retained descriptors |
| --- | --- | ---: | ---: | ---: | ---: |
| Compiler | Both | 4 | 34 | 870 | 1 |
| Tiny files | Both | 0 | 100 | 1,600 | 1 |
| Whole corpus | [Previous](plan-before.csv) | 12,391 | 0 | 400,953 | 256 |
| Whole corpus | [Candidate](plan-after.csv) | 3 | 101 | 1,676 | 2 |

The mixed tree combines the same compiler directory, tiny-file directory and three large regular files under their existing parent. On this filesystem, the switch reduced stored path bytes by **99.58%** before workers started. The workers still open and search every file. The exact plan can depend on directory order and entry types.

## Original workloads

[The process harness](../measure.c) runs the [previous build](https://github.com/dwrtz/clean/tree/c7d33f8146433b5d64ffffa733b52faa79289db3/examples/blood), candidate, locally built Blood and ripgrep or jq. Each command gets two warmups and 16 balanced rounds with a drained output pipe. Every timed invocation must agree with the reference. [Blood bbench](../../bench.sh) runs three warmups and ten samples in ABBA order per command, with individual output destinations and pinned digests. Directory output is sorted for comparison and retains duplicate rows.

Both runners launch fresh processes, include setup and output, and use warm OS page caches. Single-worker commands run on CPU 2. Parallel tree searches use the available CPU mask. The searches operate on the live input with strict mode enabled for CLean and the Blood cache disabled. No preprocessing, index or saved file list is used.

| Suite | Lower median than Blood | At least 2× | Geometric mean | Minimum |
| --- | ---: | ---: | ---: | ---: |
| [Process harness](samples.csv) | 20/20 | 14/20 | 2.907× | 1.232× |
| [Blood bbench](bbench/samples.jsonl) | 12/12 | 6/12 | 2.023× | 1.090× |

Each ratio divides the comparator's median elapsed time by the candidate's. Individual ratios are truncated to three decimal places. Bold entries miss the 2× Blood target on unrounded medians. The suites overlap. The target applies independently to every row.

[CPU accounting](cpu.csv) recorded 56.9% steal on CPU 2 during the process suite and 55.5% during bbench, including time between commands. All samples are retained. The [previous and candidate cjq binaries](host.txt) are byte-identical. Variation on those rows illustrates the noise on this shared VM. No code changes were made to the single-file scanner.

### Process harness

Times show median wall / CPU milliseconds. CPU sums user and kernel time across threads. Wins compare elapsed time within a round. Overall the candidate won 304 of 320 pairs against Blood.

| Query | Previous | Candidate | Blood | vs previous | vs Blood | Wins vs previous | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 24.38 / 20.92 | 27.07 / 21.58 | 83.50 / 77.90 | 0.900× | 3.084× | 3/16 | 16/16 |
| `dev_names` | 21.49 / 20.16 | 24.21 / 22.56 | 48.07 / 43.80 | 0.887× | **1.985×** | 9/16 | 14/16 |
| `arch_count` | 15.26 / 14.62 | 17.24 / 16.14 | 30.23 / 29.72 | 0.885× | **1.753×** | 4/16 | 14/16 |
| `lib_count` | 21.49 / 19.38 | 19.86 / 16.96 | 34.61 / 30.88 | 1.082× | **1.742×** | 11/16 | 16/16 |
| `edge_lines` | 60.48 / 23.34 | 51.25 / 29.55 | 151.75 / 94.71 | 1.179× | 2.960× | 8/16 | 15/16 |
| `dense_count` | 25.77 / 24.38 | 25.63 / 24.66 | 273.07 / 272.50 | 1.005× | 10.652× | 7/16 | 16/16 |
| `error_count` | 16.16 / 15.79 | 18.20 / 17.54 | 33.72 / 31.39 | 0.888× | **1.852×** | 8/16 | 14/16 |
| `big_packages` | 22.97 / 19.65 | 22.22 / 18.66 | 57.64 / 55.22 | 1.034× | 2.594× | 9/16 | 16/16 |
| `package_fields` | 29.36 / 22.16 | 22.85 / 18.12 | 72.66 / 61.74 | 1.285× | 3.180× | 8/16 | 15/16 |
| `sections` | 21.07 / 15.82 | 20.99 / 13.79 | 82.26 / 73.85 | 1.003× | 3.919× | 10/16 | 16/16 |
| `slow_nodes` | 17.01 / 16.27 | 22.41 / 21.75 | 80.46 / 79.07 | 0.759× | 3.590× | 6/16 | 16/16 |
| `sensor_fields` | 26.63 / 23.32 | 27.41 / 25.85 | 110.74 / 104.78 | 0.971× | 4.039× | 9/16 | 16/16 |
| `log_regex` | 30.49 / 20.41 | 30.55 / 20.56 | 81.54 / 65.66 | 0.997× | 2.668× | 8/16 | 16/16 |
| `array_filter` | 21.45 / 18.98 | 21.77 / 18.48 | 87.89 / 86.35 | 0.985× | 4.036× | 7/16 | 16/16 |
| `log_count` | 25.37 / 23.86 | 22.29 / 21.72 | 72.04 / 69.93 | 1.138× | 3.232× | 10/16 | 15/16 |
| `json_levels` | 29.26 / 25.63 | 23.51 / 21.62 | 146.88 / 138.13 | 1.244× | 6.248× | 9/16 | 16/16 |
| `json_select` | 20.32 / 19.36 | 25.97 / 21.10 | 116.92 / 112.54 | 0.782× | 4.502× | 8/16 | 16/16 |
| `tiny_files` | 55.65 / 198.77 | 62.22 / 212.15 | 83.74 / 312.35 | 0.894× | **1.345×** | 6/16 | 13/16 |
| `compiler` | 91.90 / 347.71 | 111.90 / 402.81 | 137.91 / 292.48 | 0.821× | **1.232×** | 7/16 | 12/16 |
| `rare` | 50.01 / 188.71 | 46.49 / 176.62 | 103.22 / 260.16 | 1.075× | 2.220× | 9/16 | 16/16 |

### Blood bbench

Times show median wall milliseconds. The verdict is bbench's own paired assessment. Here `compiler` uses one worker and `code` is the parallel search called `compiler` in the process harness.

| Query | Candidate | Blood | vs Blood | Output | Paired verdict |
| --- | ---: | ---: | ---: | --- | --- |
| `grep_regex` | 49.75 | 120.33 | 2.418× | pipe | Faster |
| `jq_array` | 26.16 | 131.56 | 5.029× | pipe | Faster |
| `jq_levels` | 33.57 | 113.50 | 3.380× | pipe | Faster |
| `jq_select` | 43.80 | 196.61 | 4.488× | pipe | Faster |
| `regex_count` | 29.49 | 80.30 | 2.722× | null | Faster |
| `error_latency` | 46.11 | 57.64 | **1.250×** | null | Inconclusive |
| `literal` | 33.89 | 49.82 | **1.470×** | pipe | Faster |
| `tree` | 63.59 | 85.32 | **1.341×** | null | Faster |
| `compiler` | 155.89 | 171.55 | **1.100×** | pipe | Inconclusive |
| `code` | 149.01 | 162.46 | **1.090×** | null | Inconclusive |
| `name` | 85.27 | 177.70 | 2.084× | null | Faster |
| `rare` | 73.98 | 112.49 | **1.520×** | null | Faster |

## Whole-corpus supplement

[These two searches](mixed.csv) use the same four programs, execution order, output checks and timing rules as the process suite. They start at the existing `corpus` parent. The first counts matching lines per file for `NEEDLE_A`, the second emits numbered lines for `Lineage`. Both traverse the full 12,391-file input. They are excluded from the original scores. Times show median wall / CPU milliseconds.

| Query | Previous | Candidate | Blood | vs previous | vs Blood | Wins vs previous | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `mixed_count` | 258.70 / 821.46 | 242.97 / 581.77 | 197.02 / 859.58 | 1.064× | **0.810×** | 9/16 | 3/16 |
| `mixed_lines` | 213.83 / 538.37 | 148.30 / 574.73 | 123.66 / 685.17 | 1.441× | **0.833×** | 11/16 | 6/16 |

The mixed count used 29% less CPU than the previous build. The numbered query used about 7% more CPU despite finishing earlier. These observations compare complete programs. They do not isolate the effects of batching, scheduling and VM contention.

## Holdout and decision

The [tuner](../../tune/loop.c) ran four additional directory queries with 24 pairs each. Its score takes the median of previous / candidate ratios within each query, then the geometric mean across queries. The [policy](../../policy.c) requires a wall score of at least 1.02×, a CPU score of at least 1.00×, a worst query of at least 0.85× and at least 53 wins.

| Query | Paired wall | Paired CPU | Candidate wins |
| --- | ---: | ---: | ---: |
| `structures` | 0.982× | 0.993× | 11/24 |
| `unreachable` | 0.985× | 1.099× | 11/24 |
| `returns` | 0.901× | 0.928× | 8/24 |
| `tiny-common` | 0.936× | 1.014× | 11/24 |
| Overall | 0.950× | 1.007× | 41/96 |

The wall and win thresholds failed. On the original compiler tree the candidate took 111.90 ms for `pub fn` versus 91.90 ms previously. It improved the rare search from 50.01 to 46.49 ms. The tiny-file count rose from 55.65 to 62.22 ms. These roots already had enough fanout to run in parallel. Initial job counts were identical in both builds, so the large reduction in stored paths seen on the mixed root does not apply there.

## Verification and trials

[Tree.lean](../../Tree.lean) adds proofs of record and slot bounds, insertion preserving the jobs, and bounded-prefix reordering preserving the multiset of output rows from independent jobs. The model assumes valid span lengths and independent per-job results. Native record parsing, directory enumeration, concurrency and the performance of the heuristic are outside these proofs.

[Directory tests](../../test-tree.sh) cover wrapped fanout, long names across multiple directory reads, duplicates, sorting, descriptor limits, late errors and fallback. [Fault injection](../../test-walk.c) exercises interrupted reads, malformed record boundaries, a missing name terminator and an I/O error after a good record.

Development trials also tried reversing root jobs, alternating ends of the list, using directory size, aligned read sizes, a carry buffer, an extra SIMD probe and alternative single-file prefetch and mask strategies. Results varied by query. Single-worker reads in 128 and 512 KiB chunks lost to the mapped scanner on all six tested counts. The candidate retains the previous regular-file input mapping and scanner.

## Reproduction

Follow the [build instructions](../../README.md#reproduce) including `make upstream`. Save `cgrep`, `cjq` and `tree.h` from [c7d33f8](https://github.com/dwrtz/clean/tree/c7d33f8146433b5d64ffffa733b52faa79289db3/examples/blood) in `build/incumbent`. Run serially from `examples/blood` with ripgrep and jq on PATH.

```sh
export COMPARE_BEFORE="$PWD/build/incumbent" PIN_CPU=2 RIVALS=source
export BBENCH="$PWD/build/upstream/bbench"
make check sanitize
make compare-walk
make check-tree
gcc -O2 -std=c17 -march=x86-64-v3 -pthread -Ibuild/incumbent -DROOT_PROBE lab/plan.c -o build/plan-before
gcc -O2 -std=c17 -march=x86-64-v3 -pthread -Ibuild/verified/source lab/plan.c -o build/plan-after
(cd build && ./plan-before && ./plan-after)
make require-target RESULTS=build/plain
```

The normal comparison writes `build/plain`, and the two extra searches write `build/walk/mixed.csv`. Both use the same measured executable hashes. Use `make replay-walk` to validate the saved archive and recompute the timings. Use `make require-target RESULTS=lab/walk` to apply the original 2× gate to this run. A single miss gives exit status 1.
