# Direct search with no index

The target is a 2× median speedup over source-built Blood on every task. Each runner starts new processes against the original inputs. The two suites overlap.

| Suite | CLean lower median | At least 2× | Geometric mean | Lowest ratio |
| --- | ---: | ---: | ---: | ---: |
| [Process harness](samples.csv) | 20/20 | 13/20 | 2.607× | `error_count` 1.039× |
| [Blood bbench](bbench/samples.jsonl) | 12/12 | 5/12 | 1.938× | `code` 1.028× |

CLean recorded lower medians across both suites and won 302 of 320 process-harness pairs. All JSON tasks met the 2× target. Seven grep tasks in each runner still fell short. Bbench called eight differences faster and four inconclusive, including parallel `pub fn` at 1.028×. The separate tree holdout recommended keeping the previous version. This is an experimental candidate.

## What changed

Cgrep uses the live files. The timed process gets no stored search results, posting lists, precomputed metadata, file list or watch queue. GCC still uses the existing profile-guided build recipe trained on separate inputs. The benchmark uses warm OS file caches and starts a fresh process for each sample.

- Wide directory searches split work across subtrees. A bounded queue lets workers hand off nested directories during numbered searches. A full queue or failed allocation keeps the work on the current thread. The scanner still checks every file.
- On AVX-512BW hardware, the numbered path collects LF counts, NUL checks and candidate byte masks in one pass over up to 8 KiB of legal starts. It verifies the entire literal before emitting a line. The original AVX2 scanner remains available.
- Workers build output in private mappings until validation finishes. A writable, blocking pipe can receive complete pages with `vmsplice`. The submitted pages are never modified again. Writes to files, short writes and rejected transfers use the normal output path as needed.
- Short literal counts can use 64-lane byte comparisons. Large counts with no single-worker request can use up to five workers, each claiming whole-line regions. An unusually long line can join several regions. Explicit single-worker counts retain the serial scan.
- [Count.lean](../../Count.lean) and [Tree.lean](../../Tree.lean) add five checked statements about disjoint split windows, adding region counts, bounded candidate storage, masked loads and line numbers. These proofs assume correct selection of complete rows and masks. Native traversal, worker scheduling, SIMD and OS calls are tested separately.

The experiments also tried per-file redistribution, wider worker pools, larger read buffers, alternate mapping policies, pinning each worker, more aggressive digit probes, and a static PIE build. The selected code keeps six directory workers, 32 KiB initial read buffers and portable runtime dispatch. Full-tree mapping cost more than streaming. Results varied with shared host load.

## Method

The [four-program harness](../measure.c) runs two warmups and 16 balanced rounds per workload. It times process creation, input, search and pipe output and compares every result with ripgrep or jq. The two CLean commands use strict mode. The earlier CLean version is [c024b2c](https://github.com/dwrtz/clean/tree/c024b2c1791406b258f1dffff4f79542be2b871e/examples/blood). The same cjq executable is used on both sides, so differences there reflect timing variability.

[Blood’s runner](../../bench.sh) uses three warmups and ten samples per command in ABBA order. Parity checks include full output, pinned digests and sorted directory lines with duplicate rows retained. Single-worker tasks stay pinned to CPU 2. Parallel tree searches use the allowed CPU set. Blood's cache is disabled with `BGREP_NO_CACHE=1` in both suites. The runners overlap, and some output sinks differ. The parallel `pub fn` query is named `compiler` in the process harness and `code` in bbench. Bbench's `compiler` task uses one worker.

The tables use the ratio of wall-time medians, Blood divided by CLean. A bold ratio misses 2× on unrounded values. The bbench verdict tests a separate paired comparison. Geometric means weight workloads equally. The results describe this shared Linux VM and these inputs.

## Process harness

| Workload | Prior ms | Current ms | Blood ms | Speedup | CLean ms needed for 2× | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 24.78 | 21.47 | 79.95 | 3.725× | 39.976 | 16/16 |
| `dev_names` | 19.33 | 20.28 | 29.09 | **1.434×** | 14.543 | 14/16 |
| `arch_count` | 12.87 | 11.66 | 19.19 | **1.645×** | 9.592 | 16/16 |
| `lib_count` | 23.22 | 21.68 | 30.20 | **1.393×** | 15.100 | 14/16 |
| `edge_lines` | 50.43 | 45.34 | 121.60 | 2.682× | 60.801 | 15/16 |
| `dense_count` | 23.14 | 24.85 | 198.93 | 8.006× | 99.464 | 16/16 |
| `error_count` | 16.83 | 20.54 | 21.34 | **1.039×** | 10.670 | 8/16 |
| `big_packages` | 13.89 | 12.89 | 53.30 | 4.135× | 26.651 | 16/16 |
| `package_fields` | 29.86 | 34.95 | 81.06 | 2.319× | 40.529 | 16/16 |
| `sections` | 15.52 | 15.38 | 48.26 | 3.139× | 24.131 | 16/16 |
| `slow_nodes` | 21.20 | 22.76 | 83.10 | 3.651× | 41.547 | 16/16 |
| `sensor_fields` | 44.83 | 45.70 | 155.44 | 3.402× | 77.719 | 16/16 |
| `log_regex` | 23.87 | 24.65 | 67.43 | 2.736× | 33.717 | 16/16 |
| `array_filter` | 18.46 | 20.56 | 75.85 | 3.689× | 37.923 | 15/16 |
| `log_count` | 14.39 | 15.84 | 44.48 | 2.808× | 22.242 | 16/16 |
| `json_levels` | 23.01 | 19.80 | 91.79 | 4.636× | 45.892 | 16/16 |
| `json_select` | 16.40 | 16.98 | 76.10 | 4.483× | 38.050 | 16/16 |
| `tiny_files` | 26.77 | 27.67 | 52.13 | **1.884×** | 26.067 | 15/16 |
| `compiler` | 84.72 | 67.87 | 81.55 | **1.202×** | 40.776 | 14/16 |
| `rare` | 55.41 | 45.13 | 69.89 | **1.549×** | 34.942 | 15/16 |

## Blood bbench

| Workload | CLean ms | Blood ms | Speedup | CLean ms needed for 2× | Paired verdict |
| --- | ---: | ---: | ---: | ---: | --- |
| `grep_regex` | 30.81 | 76.72 | 2.490× | 38.358 | Faster |
| `jq_array` | 17.75 | 58.47 | 3.293× | 29.234 | Faster |
| `jq_levels` | 26.20 | 80.51 | 3.073× | 40.256 | Faster |
| `jq_select` | 27.06 | 124.44 | 4.599× | 62.218 | Faster |
| `regex_count` | 25.26 | 61.63 | 2.440× | 30.813 | Faster |
| `error_latency` | 19.83 | 38.32 | **1.932×** | 19.162 | Faster |
| `literal` | 30.21 | 34.56 | **1.144×** | 17.280 | Inconclusive |
| `tree` | 42.11 | 57.67 | **1.370×** | 28.836 | Faster |
| `compiler` | 98.84 | 153.60 | **1.554×** | 76.800 | Inconclusive |
| `code` | 69.97 | 71.95 | **1.028×** | 35.977 | Inconclusive |
| `name` | 42.56 | 65.88 | **1.548×** | 32.938 | Inconclusive |
| `rare` | 53.11 | 70.62 | **1.330×** | 35.311 | Faster |

A separate [four-query check of uncached tree searches](pairs.csv) compared against c024b2c. The advisory rule returned **KEEP** with a 1.002× overall wall-time ratio, 0.980× CPU ratio and 46/96 paired wins. This check measures changes relative to the previous CLean release. It uses a different threshold from the 2× Blood comparison. The compiler recipes stayed the same throughout.

## How much of the time goes into input access?

The [input control](../read.c) maps each single file and reduces every byte with AVX2 XOR. For the compiler tree it opens and reads 2,388 files through a reusable 128 KiB buffer. The child reports a compact result without matching, line numbering or search-output formatting. The [initial controls](read.csv) ran separately. To reduce sensitivity to changing host load, a [second experiment](../controls.c) interleaved the same control with cgrep, bgrep and ripgrep on one CPU. Each child was a fresh process. The table uses all 16 [paired rounds](controls.csv) from that second experiment.

| Input | Workload | Input control ms | CLean ms | Blood ms | Budget for 2× ms |
| --- | --- | ---: | ---: | ---: | ---: |
| `independent/Packages` | `arch_count` | 13.94 | 14.49 | 21.05 | 10.52 |
| `independent/edge.log` | `error_count` | 16.58 | 18.62 | 22.00 | 11.00 |
| `corpus/log50m.txt` | `literal` | 23.07 | 22.09 | 30.70 | 15.35 |
| `corpus/compiler` | `compiler` | 74.50 | 105.43 | 128.21 | 64.11 |

Each input control exceeded half of Blood’s time. On the package search it took 13.94 ms to sweep the bytes and 14.49 ms to search them. Optimizing the matching predicate alone is unlikely to recover the difference. The controls measure one I/O strategy on a shared VM. They can run slower than the search itself and do not establish a theoretical lower bound.

## Separate count experiment with default parallelism

The [supplemental runner](../counts.c) drops `-j1` from all four commands and gives each child the same full CPU set. It compares [16 balanced rounds](counts.csv) against the previous cgrep, source-built bgrep and ripgrep. Each invocation must match the reference. The candidate had a lower median than its predecessor on all eight tasks and cleared 2× against Blood on six. Blood had the lower median on `error_count`. These results have no effect on the original score.

| Workload | Prior ms | Current ms | Blood ms | Speedup | CLean ms needed for 2× | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dev_names` | 29.97 | 16.55 | 41.98 | 2.536× | 20.990 | 15/16 |
| `arch_count` | 19.87 | 14.41 | 25.72 | **1.785×** | 12.859 | 14/16 |
| `lib_count` | 25.55 | 13.82 | 39.74 | 2.876× | 19.869 | 16/16 |
| `dense_count` | 33.60 | 23.02 | 167.54 | 7.277× | 83.769 | 16/16 |
| `error_count` | 23.99 | 23.05 | 22.40 | **0.972×** | 11.198 | 9/16 |
| `log_count` | 23.07 | 15.49 | 49.84 | 3.218× | 24.920 | 16/16 |
| `error_latency` | 23.88 | 18.08 | 37.70 | 2.085× | 18.850 | 13/16 |
| `literal` | 23.38 | 13.85 | 31.13 | 2.248× | 15.565 | 15/16 |

## Reproduce

Use the [build instructions](../../README.md#reproduce) and build the pinned upstream tools with `make upstream`. Save the previous cgrep and cjq executables in a separate directory as described in [the directory experiment](../trees/README.md#reproduction). From `examples/blood` run the following commands serially. Change `PIN_CPU` if CPU 2 is unavailable.

```sh
export RIVALS=source PIN_CPU=2
export COMPARE_BEFORE="$PWD/build/incumbent"
make check sanitize test-tune
make compare-plain
make check-tree
make diagnose-plain
make require-target RESULTS=build/plain
```

To check this archive offline after building CLean, run `make replay-direct`. To enforce the original target run `make require-target RESULTS=lab/direct`. Any single miss returns a nonzero status. Neither the read controls nor the extra parallel counts can change that decision.
