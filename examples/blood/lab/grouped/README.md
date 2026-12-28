# Direct search and independent counts on a shared input

The original challenge remains open. The candidate met 2× on the same number of workloads as [the last experiment](../native/README.md). The closest miss was `error_latency` at 1.979×. The parallel `pub fn` query was effectively tied at 1.001×. Three groups of independent counts on the same file all passed 2× against sequential Blood commands in a separate throughput test.

This experiment keeps the original two suites intact. A separate test asks how much work can be shared when a caller already has several count queries for one file. All three tests use live input, fresh processes and warm OS page caches. They use no preprocessing, indexes, saved file lists or cached answers. The Blood search cache is disabled.

## Original workloads

[The process harness](../measure.c) runs the [previous build](https://github.com/dwrtz/clean/tree/c1c1136995f7dee49bbb37b3de659a6cfc3ae5f5/examples/blood), candidate, locally built Blood and ripgrep or jq in balanced order. Each command gets two warmups and 16 measured runs with a drained output pipe. All four commands must agree. [Blood bbench](../../bench.sh) uses three warmups and ten samples per command in ABBA order with the original output destinations. It also checks the expected output digests. Directory results are sorted for comparison with duplicates retained. Both suites use strict mode, CPU 2 for single-worker commands and all available CPUs for parallel searches.

Each speedup is Blood's median elapsed time divided by the candidate's. Bold ratios miss 2× on unrounded measurements. Individual ratios are truncated to three decimal places. The suites overlap. The target applies to each row separately.

| Suite | Lower median than Blood | At least 2× | Geometric mean | Minimum |
| --- | ---: | ---: | ---: | ---: |
| [Process harness](samples.csv) | 20/20 | 13/20 | 2.520× | 1.386× |
| [Blood bbench](bbench/samples.jsonl) | 12/12 | 5/12 | 1.811× | 1.001× |

[CPU 2 accounting](cpu.csv) shows 53.2% steal time during the process suite and 43.0% during bbench, including time between measurements. All samples are retained. The two [cjq hashes](host.txt) are identical. The change from 31.11 to 43.96 ms on `package_fields` illustrates the variation possible even without code changes. CPU time also varied. Cross-session differences do not establish an optimization win.

### Process harness

Each time cell shows **wall / CPU** in milliseconds. CPU time sums user and system time across threads and can exceed elapsed time. The last columns count rounds in which the candidate finished faster than the indicated comparator. Overall the candidate won 303 of 320 pairs against Blood.

| Query | Previous | Candidate | Blood | Wall speedup | Wins vs previous | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 20.26 / 18.17 | 19.89 / 18.78 | 57.78 / 53.34 | 2.904× | 8/16 | 15/16 |
| `dev_names` | 22.09 / 17.72 | 21.02 / 20.41 | 34.02 / 32.68 | **1.618×** | 9/16 | 14/16 |
| `arch_count` | 19.66 / 18.56 | 16.93 / 16.36 | 31.73 / 30.53 | **1.873×** | 10/16 | 14/16 |
| `lib_count` | 21.19 / 20.17 | 19.08 / 18.75 | 39.50 / 38.21 | 2.069× | 8/16 | 16/16 |
| `edge_lines` | 33.19 / 25.15 | 39.56 / 27.43 | 114.15 / 87.94 | 2.885× | 6/16 | 16/16 |
| `dense_count` | 25.70 / 24.46 | 29.50 / 25.39 | 247.68 / 245.90 | 8.395× | 7/16 | 16/16 |
| `error_count` | 18.89 / 18.60 | 19.41 / 18.76 | 26.91 / 25.58 | **1.386×** | 7/16 | 13/16 |
| `big_packages` | 16.00 / 13.24 | 14.15 / 12.91 | 36.02 / 35.04 | 2.545× | 11/16 | 15/16 |
| `package_fields` | 31.11 / 25.20 | 43.96 / 40.13 | 80.14 / 72.98 | **1.823×** | 7/16 | 15/16 |
| `sections` | 15.04 / 13.80 | 14.43 / 13.68 | 47.07 / 45.68 | 3.263× | 8/16 | 15/16 |
| `slow_nodes` | 19.96 / 19.07 | 19.88 / 19.07 | 65.94 / 65.27 | 3.317× | 8/16 | 16/16 |
| `sensor_fields` | 22.94 / 20.95 | 23.77 / 22.09 | 88.86 / 85.50 | 3.738× | 6/16 | 16/16 |
| `log_regex` | 31.73 / 21.23 | 30.11 / 20.09 | 68.85 / 52.00 | 2.286× | 11/16 | 15/16 |
| `array_filter` | 20.22 / 19.04 | 25.33 / 23.56 | 75.43 / 75.07 | 2.977× | 9/16 | 16/16 |
| `log_count` | 24.62 / 22.57 | 26.63 / 25.41 | 59.54 / 56.55 | 2.235× | 11/16 | 16/16 |
| `json_levels` | 16.24 / 14.63 | 20.03 / 17.95 | 66.91 / 60.06 | 3.340× | 8/16 | 15/16 |
| `json_select` | 15.47 / 13.74 | 17.11 / 13.72 | 69.99 / 67.06 | 4.090× | 7/16 | 16/16 |
| `tiny_files` | 27.96 / 105.77 | 26.56 / 93.54 | 44.65 / 169.58 | **1.681×** | 8/16 | 14/16 |
| `compiler` | 49.69 / 197.47 | 51.99 / 172.31 | 75.62 / 177.89 | **1.454×** | 10/16 | 15/16 |
| `rare` | 33.41 / 139.24 | 33.41 / 136.48 | 60.72 / 205.29 | **1.817×** | 6/16 | 15/16 |

### Blood bbench

Times are median wall milliseconds. The verdict uses bbench's paired estimator. Here `compiler` uses one worker. The parallel version is `code` and corresponds to the process harness's `compiler`.

| Query | Candidate | Blood | Wall speedup | Output | Paired verdict |
| --- | ---: | ---: | ---: | --- | --- |
| `grep_regex` | 29.55 | 66.14 | 2.237× | pipe | Faster |
| `jq_array` | 25.65 | 64.51 | 2.514× | pipe | Faster |
| `jq_levels` | 22.24 | 63.45 | 2.852× | pipe | Faster |
| `jq_select` | 19.87 | 81.85 | 4.118× | pipe | Faster |
| `regex_count` | 22.14 | 45.44 | 2.052× | null | Faster |
| `error_latency` | 19.21 | 38.01 | **1.979×** | null | Faster |
| `literal` | 15.82 | 27.01 | **1.707×** | pipe | Faster |
| `tree` | 36.77 | 49.53 | **1.346×** | null | Faster |
| `compiler` | 96.79 | 117.22 | **1.211×** | pipe | Inconclusive |
| `code` | 80.02 | 80.14 | **1.001×** | null | Inconclusive |
| `name` | 62.06 | 79.31 | **1.277×** | null | Inconclusive |
| `rare` | 39.89 | 51.75 | **1.297×** | null | Faster |

### Candidate versus the previous build

The two holdout comparisons use four additional queries each and 24 pairs per query. The [tuner](../../tune/loop.c) takes the median of paired previous / candidate ratios within each query, then the geometric mean across the four queries. The [promotion policy](../../policy.c) requires at least 1.02× on wall time, at least 1.00× on CPU time, at least 0.85× on the worst wall-time ratio, and at least 53 wins.

| Holdout | Wall | CPU | Worst | Wins | Decision |
| --- | ---: | ---: | ---: | ---: | --- |
| [File searches](grep.csv) | 1.035× | 0.996× | 0.913× | 53/96 | KEEP |
| [Directory searches](pairs.csv) | 0.975× | 0.970× | 0.892× | 43/96 | KEEP |

The file search missed the CPU guard. The directory search missed the wall, CPU and win thresholds. Both decisions retain the previous build. The two literal holdouts, `edge-denied` and `render-done`, scored 1.116× and 1.172× on paired wall time. Neither holdout exercises grouped counts.

### What verification costs in this build

[Rebuilding both programs](../equivalence.sh) with their handwritten predicates produced [exactly the same executables](equivalence.txt) as the checked versions. Deliberately changing a predicate boundary changed both the binary and the test result for each program. This check isolates the runtime cost of choosing the generated predicates with GCC 14.2 and these training inputs.

In an [untimed trace](trace.csv), 12 of the 14 below-target rows across the overlapping suites bypassed all four generated predicates. Only `package_fields` and `error_latency` evaluated them. The earlier [input controls](../native/README.md#input-cost-and-default-parallelism) also illustrate how much time file access can consume. They are from a different run and do not establish a lower bound on elapsed time.

## Changes

* For large single-literal counts the interleaved SIMD path validates hits on 5–16 byte literals by comparing two overlapping or adjacent words. The code reads unaligned words with `memcpy`. A wildcard uses the existing candidate check. The three-byte path retains the vector newline mask.
* Directory workers that run to completion use direct Linux calls for opening, reading and closing each file. This avoids cancellation checks and keeps error reporting for each close. A development variant that batched closes lost that error reporting and was dropped.
* The [grouped command](../../cgrep.c) opens and maps one regular file. It chooses a filter for each pattern once during the timed invocation. It then processes every pattern on each 256 KiB tile, extending to the next LF or EOF, so even very long lines stay intact. Every query has independent line state. A tile can be scanned several times while it is still in cache. Counts are emitted in argument order, including zeroes and duplicates.
* [Count.lean](../../Count.lean) proves that the two reads fit within the literal, agreement on both words covers the literal, cutting at a found LF advances within bounds, and summing per-tile counts preserves the ordered result given a partition into complete rows. These are model proofs. The C implementation and its choice of row boundaries also receive differential and sanitizer tests.

## Supplemental grouped throughput

[The additional runner](../groups.c) compares sequential invocations of each program with one `cgrep --counts -j1` invocation. All run on CPU 2. Each group uses the same file, original patterns and query order across all three arms. The runner compares each result with the corresponding ripgrep count, including order in the combined output. Two warmups precede 12 rounds covering the six execution orders twice each. [Raw timings](groups.csv) for the separate arms sum all constituent process times **within each round** before taking medians.

| Group | File | Original queries |
| --- | --- | --- |
| packages | `independent/Packages` | `dev_names`, `arch_count`, `lib_count` |
| edge | `independent/edge.log` | `dense_count`, `error_count` |
| log | `corpus/log50m.txt` | `log_count`, `literal`, `error_latency` |

Times are median wall / CPU milliseconds per complete group. Speedups use wall time. Wins compare the grouped command with the Blood total in the same round.

| Group | Separate cgrep | Grouped cgrep | Separate Blood | vs separate cgrep | vs Blood | Wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| packages | 61.26 / 56.67 | 39.42 / 37.95 | 113.20 / 106.00 | 1.554× | 2.871× | 12/12 |
| edge | 38.68 / 37.74 | 32.84 / 32.02 | 245.10 / 242.65 | 1.178× | 7.464× | 12/12 |
| log | 49.44 / 47.70 | 26.09 / 25.75 | 104.19 / 101.28 | 1.894× | 3.993× | 12/12 |

The comparison measures the benefit of sharing startup, mapping and cache residency against running separate commands sequentially. It requires knowing the query set at launch. It gives no speedup estimate for a single query or a concurrent batch, and contributes zero rows to the original target.

## Reproduction

From `examples/blood`, follow the [build instructions](../../README.md#reproduce) including `make upstream`. Save the previous executables in `build/incumbent` as `cgrep` and `cjq`. With rg and jq on PATH, run the steps serially.

```sh
export COMPARE_BEFORE="$PWD/build/incumbent" PIN_CPU=2 RIVALS=source
export BBENCH="$PWD/build/upstream/bbench"
make check sanitize test-tune
make equivalence trace-predicates
make compare-plain
make compare-groups
make check-tree
sh tune/data.sh holdout
(
    set -eu
    cd build
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
    ./tune-loop oracle cgrep holdout bin/rg "$dir"
    ./tune-loop sample cgrep holdout "$dir" "$COMPARE_BEFORE/cgrep" ./cgrep >grep.csv
    ./tune-loop report cgrep holdout <grep.csv
)
make require-target RESULTS=build/plain
```

Use `make replay-groups` to verify the archived checksums and recompute the results. Use `make require-target RESULTS=lab/grouped` to enforce the 2× goal on this archive. The latter exits with status 1 for any miss.
