# Streaming single-file counts

Both single-file checks passed the promotion policy on all five CPU assignments. The four new queries ran **1.182–1.211×** as fast as [the previous cgrep](https://github.com/dwrtz/clean/commit/29f474d392a9b5a0a641010d5982a2bea7342068). The directory check passed once in five runs. The directory implementation and cjq source did not change.

The revised build reached **2× on 19 of 32 entries** against source-built Blood. That total is unchanged from the preceding experiment. Both suites had a geometric mean above 2×. Thirteen grep entries still missed the per-workload target. The results remain on the experimental branch.

## Direct comparison with Blood

| Runner | Lower CLean median | At least 2× | Geometric mean | Lowest ratio |
| --- | ---: | ---: | ---: | ---: |
| [Process harness](samples.csv) | 20/20 | 14/20 | 2.744× | 1.222× |
| [Blood bbench](bbench/samples.jsonl) | 12/12 | 5/12 | 2.117× | 1.053× |

Blood’s runner classified ten differences as faster and two as inconclusive, `literal` and `compiler`. Its published regex and array workloads reached 2.237× and 3.880× respectively. The two suites overlap. In particular, the process harness calls the parallel `pub fn` search `compiler`. Bbench calls that search `code` and uses `compiler` for the single-worker search.

The table lists every miss. Times are wall medians in milliseconds. Speedup is Blood divided by CLean. The required time is half Blood’s median, and the gate uses unrounded values.

| Suite | Workload | CLean | Blood | Speedup | Required time |
| --- | --- | ---: | ---: | ---: | ---: |
| Process | `dev_names` | 8.60 | 10.85 | 1.263× | 5.43 |
| Process | `arch_count` | 6.72 | 8.97 | 1.334× | 4.49 |
| Process | `lib_count` | 6.04 | 9.35 | 1.549× | 4.67 |
| Process | `error_count` | 7.13 | 8.72 | 1.222× | 4.36 |
| Process | `tiny_files` | 8.44 | 13.66 | 1.618× | 6.83 |
| Process | `rare` | 9.13 | 14.67 | 1.607× | 7.34 |
| bbench | `error_latency` | 8.80 | 14.76 | 1.677× | 7.38 |
| bbench | `literal` | 8.49 | 11.02 | 1.298× | 5.51 |
| bbench | `tree` | 13.61 | 21.45 | 1.576× | 10.73 |
| bbench | `compiler` | 41.74 | 43.95 | 1.053× | 21.98 |
| bbench | `code` | 10.94 | 20.06 | 1.834× | 10.03 |
| bbench | `name` | 15.26 | 23.74 | 1.556× | 11.87 |
| bbench | `rare` | 13.53 | 24.51 | 1.811× | 12.26 |

In the process harness, the ratios against the previous cgrep were 1.137× for `arch_count`, 1.109× for `lib_count`, 1.138× for `error_count` and 0.986× for `dev_names`. The previous and current [cjq executables](host.txt) were byte-identical. Their time ratios still ranged from 0.922× to 1.206×, illustrating how much individual timings can move on this VM.

## Replication against the previous build

We froze both executables. The original [single-file](cgrep/pairs.csv) and [directory](tree/pairs.csv) checks kept their queries. We added [four previously untimed queries](stream/pairs.csv) on existing inputs before release timing. They count `Maintainer: `, `Tag`, `DEBUG.*msg=eta` and `route=/`. Those query and input combinations are excluded from profile training. The historical holdout has been used in earlier experiments.

Each cell reports a wall-time ratio against the previous build across four commands, with 24 alternating pairs per command. The [policy](../../policy.c) requires 1.02× wall time, at least 1.00× CPU efficiency, a worst case of at least 0.85× and 53 or more wins in 96 pairs. Each ratio is a geometric mean of per-command median paired ratios. The CPU column identifies the pin for single-worker commands. Directory commands always retained the full 0–8 mask.

| CPU | Original file check | New file check | Directory check |
| --- | ---: | ---: | ---: |
| [8](cgrep/host.txt) | 1.104× pass | 1.182× pass | 0.941× keep |
| [0](repeat/0) | 1.176× pass | 1.211× pass | 1.037× pass |
| [2](repeat/2) | 1.092× pass | 1.198× pass | 0.969× keep |
| [4](repeat/4) | 1.154× pass | 1.208× pass | 1.014× keep |
| [6](repeat/6) | 1.154× pass | 1.183× pass | 0.965× keep |

The first new check won 71/96 comparisons. `route` gained 1.613× and `debug-eta` fell to 0.990×. The first directory check won 39/96 and used more CPU time than the previous build. We added the four replications after observing high VM contention during the first comparison. Every run is included. The replications cover holdouts only.

## Input cost

The [control](../read.c) maps and XORs the regular files and traverses the compiler tree with a reusable read buffer. The [paired diagnostic](controls.csv) gives all four programs one CPU and 16 rounds. It uses a separate set of process launches, so its medians and budgets differ from the original runners.

| Query | Input control ms | cgrep ms | Blood ms | Budget for 2× ms |
| --- | ---: | ---: | ---: | ---: |
| Package architecture | 7.419 | 7.051 | 9.533 | 4.766 |
| Error count | 5.175 | 5.524 | 6.404 | 3.202 |
| Literal count | 5.923 | 5.691 | 7.418 | 3.709 |
| Single-worker compiler | 25.043 | 35.306 | 35.746 | 17.873 |

The input control exceeded the 2× budget in all four cases. Cgrep itself beat that control twice. The control uses different instructions and access patterns. These measurements do not establish a lower bound. Exploratory tree tests tried 64 KiB reads, page-aligned refills with suffix space and `O_NOATIME` with fallback. None gave a consistent enough gain to change the existing 32 KiB path. The VM denied `io_uring_setup`. [Default parallel counts](counts.csv) and [separate input-only samples](read.csv) are supplemental and excluded from the gate.

## Implementation and checks

For plan 3, [cgrep](../../cgrep.c) scans large counts in input order on AVX-512BW CPUs. The preceding version rotated between 16 line-aligned regions. For a literal probe of at least five bytes, the new code filters 16 KiB of legal starts per tile and prefetches 8 KiB ahead where possible. Each 64-byte block writes its offset and candidate mask to the next available slot. Only a nonzero mask advances the slot index. The matcher visits those blocks in order and verifies complete matches, carrying its line state across tile boundaries. This works for a literal alone and a literal side of a two-piece pattern. Three-byte literals use exact masks in groups of eight vectors, with a borrow flag to remember an unfinished matching line. Short tails share the existing scalar checks. Other processors retain the AVX2 fallback.

[Count.lean](../../Count.lean) adds six required theorems. They bound the next slot, the shifted loads and the prefetches, show that writing a block maintains the ordered live entries and establish that eliminating empty masks preserves visitor state across tiles. The visitor must leave its state unchanged for an empty mask. The model assumes the native code produces the specified masks and implements the visitor correctly. It does not verify the intrinsics, system calls or compiled binary.

The [differential tests](../../test-grep.sh) cover full and empty mask buffers, shifts beyond one vector, tile boundaries, overlapping hits, unterminated rows and exact end-of-file reads. Normal tests and AddressSanitizer and UndefinedBehaviorSanitizer builds passed. Leak detection was disabled. The candidate, tuner and cjq rebuilt byte-for-byte.

## How to reproduce

The [original harness](../measure.c) uses two warmups, 16 balanced rounds, drained pipes and output comparisons on every invocation. [Blood bbench](../../bench.sh) uses three warmups, ten samples in ABBA order and task-specific output sinks with parity checks. Both runners start fresh processes against live input with warm OS page caches. No application cache, search index, saved file list or preprocessing is used. Blood was [built from source](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7). CLean runs in strict mode using the existing profile-guided recipes.

The [host](host.txt) is a shared AMD EPYC VM with nine logical CPUs. [CPU 8](cpu.csv) recorded 20.01% steal during the process harness and 20.74% during bbench. Each holdout has its own counters. The counters are coarse and include other activity during the interval. We did not adjust samples for steal time or exclude any samples. Dedicated hardware would help resolve the inconclusive comparisons.

From `examples/blood`, use `make replay-stream` to validate the archive and recompute the results. Use `make require-target RESULTS=lab/stream` to check the original 2× goal. It fails on any miss.

For a new comparison, follow the [build instructions](../../README.md#reproduce) including `make upstream`. Save cgrep and cjq from [29f474d](https://github.com/dwrtz/clean/tree/29f474d392a9b5a0a641010d5982a2bea7342068/examples/blood) in `build/incumbent`. The recorded CPU settings below require those CPUs in your affinity mask. Omit `REPEAT_CPUS` to skip replications.

```sh
export COMPARE_BEFORE="$PWD/build/incumbent"
export PIN_CPU=8 REPEAT_CPUS="0 2 4 6"
export BBENCH="$PWD/build/upstream/bbench"
make check sanitize
make compare-stream
```

The final line gives the new archive directory. Pass it to `sh lab/replay-stream.sh` to replay that run.
