# Checking agent-directed optimizations to cgrep

## Why directory search changed

In [the previous run](../../tune/results/evaluation.csv), cgrep lost to Blood on two recursive searches with line numbers. Both searched the same 2,388-file public Blood compiler source snapshot, totaling 103,357,273 bytes. Neither command compiled any code. `pub fn` produced 16,120 matching lines and `VM_MAX_BYTES` produced 202. With a drained pipe, Blood won 14/16 and 11/16 rounds respectively. That left an important gap in a tuning loop whose candidate selection used single-file work.

An agent chose and tested changes to per-file scanning, I/O and work distribution. The [new implementation](../../tree.h) processes up to 64 literal starts at a time. It tracks unsigned byte minima while searching, then checks the remaining suffix for embedded NULs before releasing staged output. Each worker starts with a reusable 32 KiB buffer. It scans through the last complete line, carries the unfinished suffix and next line number to the next read, and grows the buffer if a single line fills it.

Numbered searches claim four files at a time from a shared list. Wide, unsorted counts still distribute subtrees. Up to six workers run here, bounded by CPU affinity and available work. The previous limit was 16, so the old build used up to nine workers on this VM. We also enabled GCC's partial-training option for cgrep. This keeps unvisited tree functions eligible for normal optimization when the profile contains only single-file work. These choices are empirical. They may need revisiting on hosts with other storage or core counts.

[Tree.lean](../../Tree.lean) proves that folding unsigned minima detects a zero byte, that guarded paired loads and suffix moves are in bounds, and that numbering complete lines across a split preserves the ordered rows. The model assumes correct line boundaries and match decisions. The native vector implementation, directory traversal, threading, compiler, measurement harness and elapsed time are outside these proofs.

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

The second median rose by 3.8% even though the new binary won more paired rounds. That is weak evidence of a repeatable slowdown. Instrumenting the brace predictor showed 41,556 fallbacks to direct search in 51,622 attempts on each package input. The variable record lengths made the first-row width a poor predictor. Switching off an inaccurate predictor experimentally reduced CPU time in both queries, but elapsed time improved on only one. We kept cjq unchanged. In the new run the two cjq binaries are byte-identical, which provides a control for timing noise.
