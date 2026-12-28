# Checking agent-directed optimizations to cgrep

The aligned candidate recorded **20 lower medians in 20 workloads** against source-built Blood in the [four-way process benchmark](aligned/samples.csv). It won 300 of 320 within-round comparisons and had a 2.45× geometric mean speedup. Every measured command exited successfully and matched the reference output. The closest margin was just 0.8% on `pub fn`. Given the noise and the previous run, that one is a practical tie.

### Four-way process benchmark

Times are median milliseconds. Original means [bff546c](https://github.com/dwrtz/clean/commit/bff546cc6798f206e3bce5b2a31d96b59ee6d306). Wins count rounds where CLean was faster than Blood. [Commands](../measure.c) and [host and binary hashes](aligned/host.txt) accompany the samples.

| Workload | Original | Aligned | Blood | vs Blood | Wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 12.29 | 12.80 | 44.82 | 3.50× | 16/16 |
| `dev_names` | 13.69 | 13.63 | 18.12 | 1.33× | 16/16 |
| `arch_count` | 11.92 | 12.59 | 17.28 | 1.37× | 15/16 |
| `lib_count` | 17.30 | 19.90 | 30.51 | 1.53× | 15/16 |
| `edge_lines` | 29.34 | 28.66 | 90.33 | 3.15× | 16/16 |
| `dense_count` | 19.17 | 21.40 | 164.61 | 7.69× | 16/16 |
| `error_count` | 16.21 | 18.62 | 20.86 | 1.12× | 11/16 |
| `big_packages` | 11.48 | 12.26 | 34.05 | 2.78× | 16/16 |
| `package_fields` | 23.34 | 20.58 | 50.50 | 2.45× | 16/16 |
| `sections` | 10.87 | 10.74 | 32.75 | 3.05× | 16/16 |
| `slow_nodes` | 13.42 | 12.89 | 48.47 | 3.76× | 16/16 |
| `sensor_fields` | 19.15 | 18.84 | 66.46 | 3.53× | 16/16 |
| `log_regex` | 21.21 | 20.72 | 61.50 | 2.97× | 16/16 |
| `array_filter` | 14.56 | 14.96 | 55.45 | 3.71× | 16/16 |
| `log_count` | 13.19 | 13.48 | 35.15 | 2.61× | 15/16 |
| `json_levels` | 17.90 | 15.95 | 63.59 | 3.99× | 16/16 |
| `json_select` | 14.12 | 14.69 | 62.35 | 4.24× | 16/16 |
| `tiny_files` | 34.26 | 29.42 | 44.13 | 1.50× | 15/16 |
| `compiler` | 96.99 | 71.58 | 72.14 | 1.01× | 11/16 |
| `rare` | 58.19 | 41.61 | 48.64 | 1.17× | 10/16 |

The biggest gains against the original cgrep came on the two target searches. The new cgrep won 16/16 rounds against the original for `pub fn` and 14/16 for `VM_MAX_BYTES`. The seven independent single-file searches showed a tradeoff. Five had higher medians than the original and the geometric mean speed ratio was 0.94×. They all remained faster than Blood. Cjq was unchanged. The controls show how much wall times can vary on this host.

### Blood's own benchmark runner

In the separate [12-task run](aligned/bbench/samples.jsonl), the same binaries gave CLean lower medians across all twelve tasks. Blood's bbench classified nine as faster and three as inconclusive. The four public compiler tasks use shorter relative paths than the four-way harness. Three also send output to the null device. The two sets of workloads overlap and should be reported separately.

| Workload | Output | CLean ms | Blood ms | vs Blood | bbench verdict |
| --- | --- | ---: | ---: | ---: | --- |
| Log regex output | pipe | 29.67 | 69.50 | 2.34× | Faster |
| JSON array filter | pipe | 17.30 | 66.40 | 3.84× | Faster |
| JSON level | pipe | 25.77 | 93.59 | 3.63× | Faster |
| JSON filter and projection | pipe | 16.96 | 94.78 | 5.59× | Faster |
| Regex count | null | 12.51 | 31.33 | 2.51× | Faster |
| Error and latency count | null | 16.00 | 26.12 | 1.63× | Faster |
| Literal count | pipe | 16.61 | 25.01 | 1.51× | Faster |
| 10,000 files | null | 26.63 | 40.15 | 1.51× | Faster |
| Single-threaded `pub fn` | pipe | 78.08 | 91.45 | 1.17× | Inconclusive |
| Parallel `pub fn` | null | 51.27 | 54.54 | 1.06× | Inconclusive |
| Parallel `Lineage` | null | 29.92 | 40.55 | 1.36× | Inconclusive |
| Parallel `VM_MAX_BYTES` | null | 30.65 | 45.31 | 1.48× | Faster |

The earlier [first-candidate run](workers/bbench/samples.jsonl) had eleven lower medians. Single-threaded `pub fn` was slower in that run. Across runs, the compiler searches still have less certain margins than the log and JSON workloads.

## Why directory search changed

In [the previous run](../../tune/results/evaluation.csv), cgrep lost to Blood on two recursive searches with line numbers. Both searched the same 2,388-file public Blood compiler source snapshot, totaling 103,357,273 bytes. Neither command compiled any code. `pub fn` produced 16,120 matching lines and `VM_MAX_BYTES` produced 202. With a drained pipe, Blood won 14/16 and 11/16 rounds respectively. That left an important gap in a tuning loop whose candidate selection used single-file work.

The [first candidate](https://github.com/dwrtz/clean/commit/21bde8d50912124535f909fe3b0351e7f923fcae) changed the scanner, then the next pass refined cache-line alignment and newline counting. An agent chose and tested changes to per-file scanning, I/O and work distribution. The [new implementation](../../tree.h) processes up to 64 literal starts at a time. It tracks unsigned byte minima while searching, then checks the remaining suffix for embedded NULs before releasing staged output. Each worker starts with a reusable 32 KiB buffer. It scans through the last complete line, carries the unfinished suffix and next line number to the next read, and grows the buffer if a single line fills it.

Numbered searches claim four files at a time from a shared list. Wide, unsorted counts still distribute subtrees. Up to six workers run here, bounded by CPU affinity and available work. The previous limit was 16, so the old build used up to nine workers on this VM. We also enabled GCC's partial-training option for cgrep. This keeps unvisited tree functions eligible for normal optimization when the profile contains only single-file work. These choices are empirical. They may need revisiting on hosts with other storage or core counts.

[Tree.lean](../../Tree.lean) proves that folding unsigned minima detects a zero byte, that guarded paired loads and suffix moves are in bounds, and that numbering complete lines across a split preserves the ordered rows. The model assumes correct line boundaries and match decisions. The native vector implementation, directory traversal, threading, compiler, measurement harness and elapsed time are outside these proofs.

## Aligned candidate

The second version puts worker state and the initial read buffers on 64-byte boundaries. Each worker's output cursor can change independently of its neighbors. Long gaps between matching lines are counted with four independent 32-byte newline comparisons. Shorter gaps use the same remainder handling. File format, literal semantics, output staging and thread cap are unchanged from the first candidate.

We froze the binary, then repeated the four-query check versus the original [bff546c](https://github.com/dwrtz/clean/commit/bff546cc6798f206e3bce5b2a31d96b59ee6d306) build. These were now familiar queries. The [raw pairs](aligned/pairs.csv) gave a 1.326× geometric mean wall speedup and 1.223× CPU speedup, with 77 wins in 96 pairs. This passes the same promotion rule. Both candidates were tested against the original release in separate runs, so their aggregate scores do not establish the speedup of one candidate over the other.

| Directory query | Original ms | Aligned ms | Paired speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Numbered `pub struct ` lines | 54.86 | 43.41 | 1.312× | 19/24 |
| Numbered `unreachable` lines | 60.58 | 36.29 | 1.473× | 22/24 |
| Counts of `return ` | 58.04 | 42.90 | 1.297× | 17/24 |
| Counts of `gamma ` across 10,000 files | 33.38 | 27.37 | 1.235× | 19/24 |

## First candidate and separate queries

We froze the candidate before checking four additional queries. These use the same input trees as the development experiments, with different queries. Each pair compared complete process times in alternating order, with two warmup pairs then 24 measured pairs. Both executables ran with `--strict-fast` and had to match ripgrep after sorting complete output lines, preserving duplicates. The timer stopped before sorting.

| New query | Previous ms | Candidate ms | Paired speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Numbered `pub struct ` lines | 58.79 | 42.12 | 1.405× | 21/24 |
| Numbered `unreachable` lines | 48.92 | 39.12 | 1.252× | 19/24 |
| Counts of `return ` | 62.53 | 48.27 | 1.238× | 19/24 |
| Counts of `gamma ` across 10,000 files | 31.91 | 26.95 | 1.143× | 15/24 |

The [96 raw pairs](workers/pairs.csv) produced a geometric mean of 1.256× for paired wall speedups and 1.251× for paired CPU speedups. The candidate won 74 pairs and passed the [CLean-checked promotion rule](../../Policy.lean). Displayed milliseconds are separate medians. The paired statistic is the median of each task's time ratios. [Binary hashes](workers/binaries.sha256) identify the builds.

The [first 20-workload run](workers/samples.csv) gave this candidate 19 lower medians than Blood. The remaining gap was parallel `pub fn` at 61.46 ms versus 60.50 ms. It beat the previous cgrep at 80.13 ms in the same run. On `VM_MAX_BYTES` cgrep took 37.54 ms versus 43.83 ms for Blood and 55.63 ms previously.

In the [first bbench run](workers/bbench/samples.jsonl), parallel `pub fn` went to the null device. It took 49.27 ms versus 51.16 ms for Blood. Single-threaded `pub fn` to a pipe took 96.10 ms versus 87.68 ms. The runner called all four compiler comparisons inconclusive. The variability and the different output destinations matter when interpreting small gaps.

## What the two JSON regressions meant

The earlier comparison used two queries on the same 68,829 Debian package records. They were independent of the tuning inputs, but they were related tests. The regressions referred to [two CLean versions](../../tune/README.md#broader-evaluation). Both commands still ran substantially faster than Blood.

| Query | CLean 6b00b58 | CLean bff546c | Blood | Wins over previous CLean | Wins over Blood |
| --- | ---: | ---: | ---: | ---: | ---: |
| Names of packages ≥1 MiB from an array | 7.73 ms | 8.95 ms | 25.61 ms | 6/16 | 16/16 |
| Name, section and size for packages ≥64 KiB from NDJSON | 13.05 ms | 13.54 ms | 34.80 ms | 9/16 | 15/16 |

The second median rose by 3.8% even though the new binary won more paired rounds. That is weak evidence of a repeatable slowdown. Instrumenting the brace predictor showed 41,556 fallbacks to direct search in 51,622 attempts on each package input. The variable record lengths made the first-row width a poor predictor. Switching off an inaccurate predictor experimentally reduced CPU time in both queries, but elapsed time improved on only one. We kept cjq unchanged. In both new runs the two cjq binaries are byte-identical, which provides a control for timing noise.

## Reproduction

From `examples/blood`, run `make replay-tree` to verify the archived file hashes and recompute both sets of results with a C compiler, Make, awk, coreutils and jq. Replay also checks that the four-query test and both benchmark runners identified the same candidate.

For a fresh comparison, build CLean and the [pinned source tools](../../README.md#reproduce). Put the two executables you want to compare against in a separate directory. For this experiment we saved the profile-guided builds from [bff546c](https://github.com/dwrtz/clean/commit/bff546cc6798f206e3bce5b2a31d96b59ee6d306) before changing the sources. For an agent-directed optimization run, save the known-good binaries before the agent edits the program, then rebuild the changed sources for every check.

```sh
# At the baseline revision
make all
mkdir -p build/incumbent
cp build/cgrep build/cjq build/incumbent/

# After changing the sources in the same checkout
make check-tree COMPARE_BEFORE="$PWD/build/incumbent"
make compare COMPARE_BEFORE="$PWD/build/incumbent"
make suite RIVALS=source BBENCH=build/upstream/bbench
make sanitize test-tune
```

`check-tree` reports a decision and stores raw pairs in a new directory under `build/`. It leaves installation and source control to the agent. `compare` stores the 20-task run in `build/measurements/`. `suite` writes the separate Blood-runner results to `build/results/source/`. Copy results that you want to keep before repeating either runner. We disabled leak tracing with `ASAN_OPTIONS=detect_leaks=0` because the sandbox prevents LeakSanitizer from tracing processes.

The two CLean builds, Blood and the stock tools ran on one shared Xeon Platinum 8370C Linux VM with nine available logical CPUs. The same reference binaries and generated inputs were used throughout. Only compare elapsed times within the same experiment. The 20-task harness drains a pipe for every command, validates every invocation and rotates execution order across 16 rounds. Blood’s own runner uses the original mix of null and pipe output with ten samples after three warmups. It checks sorted directory outputs separately. The public source snapshot differs from Blood’s private website snapshot. No persistent result cache was used.
