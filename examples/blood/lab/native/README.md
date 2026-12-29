# Does CLean slow down direct search?

For these builds, replacing both generated predicates in each program with their handwritten originals produced **the same executable, byte for byte**. This also held on [the previous search build](https://github.com/dwrtz/clean/tree/281843c8ba59c470075d9b3a2026f8fac507ce1d/examples/blood). The remaining gap comes from work shared by both builds.

## What the comparison isolates

[The build experiment](../equivalence.sh) checks the SHA-256 manifest, copies the captured sources to an isolated directory and compares three builds of each program. Each uses GCC 14.2 with the same x86-64-v3 options, plan and separate profile training. The program sees no search index or evaluation input during training.

1. Compile the generated predicates and compare the whole executable with the one on disk.
2. Substitute the original [search](../../search.c) or [query](../../query.c) C and compare the whole executable with step 1.
3. Change a predicate boundary deliberately. Check both a different executable and the exact predicted output change on a small input. These controls catch a stale binary or unused substitution.

The checked and handwritten [hashes](equivalence.txt) and [previous hashes](previous/equivalence.txt) match the candidate and previous binaries in [the process run](host.txt). The script fails on any byte difference. Another compiler, training set or version could generate different code.

[An untimed trace](../trace.sh) injects counters into disposable generated C, then runs every strict-mode query once. The counters report source-level evaluations, including calls GCC could ordinarily inline. They never enter a timed executable. Process outputs must agree with the release. The bbench cases reuse [the same argument lists](../bbench.sh) and check the pinned output digests, sorting only tree output.

On the [previous run](../direct/README.md), 13 of 14 below-target rows across the two overlapping suites [never executed any generated predicate](previous/trace.csv). Only `error_latency` did, evaluating `cl_ms` 24,926 times. [The new scan](trace.csv) has exactly the same counts on all 32 rows.

This experiment covers four scalar predicates. CLean also checks model properties and binds source files into the verified snapshot. GCC compiles the native planners, SIMD code, directory traversal, file access and threading. These native implementations do not need to fit the scalar subset. The comparison says nothing about the cost of verification during a build or other programs that require different representations to become verifiable.

## How much of the input is unavoidable?

Consider a nonmatching row with enough space for the literal inside one aligned 64-byte file block. Replace that span with the literal. Size and line boundaries stay fixed, and the answer increases by one. A reader ignoring the entire block on the original input would make the same observations on the changed input. This holds even if it chooses the next read based on everything it has seen so far.

[Access.lean](../Access.lean) proves the change in matching-row count, necessity of a witnessed block and a lower bound from distinct witnesses. It assumes the output is determined by the observed blocks and fixed metadata, with no other source of content information. [The C diagnostic](../demand.c) counts distinct blocks containing these spans on the actual inputs. CLean checks the abstract proof. The native witness enumeration is separate, with matching-row totals cross-checked using ripgrep.

| Literal count | File blocks | Required at minimum | Fraction |
| --- | ---: | ---: | ---: |
| `arch_count` | 884,921 | 884,919 | 99.9998% |
| `lib_count` | 884,921 | 714,834 | 80.78% |
| `error_count` | 676,015 | 654,551 | 96.82% |
| `literal` | 786,675 | 766,847 | 97.48% |

[Raw counts](demand.csv) use file offsets starting at zero, with a partial last block counted once. “Observe” can mean reading a single byte of the block. The result does not count physical memory transfers or imply a wall-time lower bound. Cache residency, overlapping reads and instruction scheduling still matter.

## Candidate

The new single-worker plan rotates through 16 independent regions, working on 256 possible starts per turn. It prefetches 512 bytes ahead in each region where the prefetch fits. It uses AVX-512BW for a literal probe of length three or five through 64 on counts of at least 8 MiB, when searching from the left or counting a single literal. If any proposed split lacks a nearby LF, the existing scan handles the whole range. Each region carries its own state, so overlapping hits on the same line count once. [Count.lean](../../Count.lean) adds proofs about shifted loads, lookahead, tail length and rotating two independent line-state computations.

The unsorted single-worker directory path processes files as it discovers them, reusing a path buffer and retaining output until validation finishes. It avoids building a second list of every file. The sorted path and parallel scheduler retain their existing behavior.

Exploratory runs tried a combined newline and suffix test, mapping policies, and different numbers of interleaved regions and prefetch distances. The selected region count and distance were informed by development runs on these inputs. The results below are fresh measurements on known workloads. A separate tree holdout tests the directory candidate on other patterns.

## Direct results

| Suite | Lower median than Blood | At least 2× | Geometric mean |
| --- | ---: | ---: | ---: |
| [Process harness](samples.csv) | 20/20 | 13/20 | 2.719× |
| [Blood bbench](bbench/samples.jsonl) | 12/12 | 5/12 | 1.968× |

Both runners use warm filesystem caches and fresh processes. All setup inside each search, file access and output count toward elapsed time. No input indexes, precomputed file lists or cached answers were used. Blood’s search cache was disabled. Single-worker commands used CPU 2 and parallel tree commands used the available CPU set. Strict-mode parity checks include duplicate-preserving sorts for directory results. The suites overlap.

[Linux CPU accounting](cpu.csv) recorded 62.4% steal time on CPU 2 during the process suite and 47.3% during bbench, including intervals between samples. All samples were kept. The cjq build is byte-identical in the previous and candidate columns. Its variation illustrates the timing noise. Compare programs within a run. Absolute times across sessions are unreliable.

Wall times are medians in milliseconds. Ratios divide Blood time by candidate time and are truncated to three decimal places. Bold entries fall below 2× on unrounded medians. The bbench verdict uses its own paired estimator.

### Process harness

The harness ran two warmups and 16 balanced rounds, each including the previous build, candidate, Blood and ripgrep or jq. The candidate won 303 of 320 pairs against Blood. Every command wrote to a drained pipe.

| Query | Previous ms | Candidate ms | Blood ms | Ratio | Wins vs previous | Wins vs Blood |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 38.03 | 37.13 | 129.44 | 3.486× | 8/16 | 16/16 |
| `dev_names` | 28.79 | 26.01 | 43.49 | **1.672×** | 11/16 | 14/16 |
| `arch_count` | 19.45 | 17.59 | 27.04 | **1.537×** | 8/16 | 14/16 |
| `lib_count` | 23.02 | 19.78 | 30.37 | **1.535×** | 11/16 | 14/16 |
| `edge_lines` | 41.15 | 46.32 | 138.24 | 2.984× | 6/16 | 16/16 |
| `dense_count` | 37.75 | 32.75 | 334.63 | 10.218× | 10/16 | 16/16 |
| `error_count` | 28.54 | 22.52 | 35.91 | **1.594×** | 12/16 | 14/16 |
| `big_packages` | 31.04 | 40.44 | 101.21 | 2.503× | 4/16 | 13/16 |
| `package_fields` | 31.64 | 39.62 | 98.45 | 2.484× | 4/16 | 16/16 |
| `sections` | 17.38 | 15.62 | 62.36 | 3.992× | 8/16 | 16/16 |
| `slow_nodes` | 26.64 | 20.61 | 80.28 | 3.895× | 12/16 | 16/16 |
| `sensor_fields` | 40.40 | 44.69 | 167.31 | 3.743× | 8/16 | 15/16 |
| `log_regex` | 108.85 | 95.48 | 226.09 | 2.368× | 9/16 | 16/16 |
| `array_filter` | 28.76 | 25.03 | 109.00 | 4.355× | 9/16 | 16/16 |
| `log_count` | 25.37 | 24.59 | 62.96 | 2.560× | 9/16 | 15/16 |
| `json_levels` | 19.20 | 19.78 | 93.51 | 4.727× | 9/16 | 16/16 |
| `json_select` | 22.53 | 19.10 | 84.55 | 4.427× | 14/16 | 16/16 |
| `tiny_files` | 33.57 | 34.55 | 47.56 | **1.376×** | 7/16 | 14/16 |
| `compiler` | 69.49 | 69.19 | 105.96 | **1.531×** | 9/16 | 14/16 |
| `rare` | 43.82 | 42.37 | 73.37 | **1.731×** | 9/16 | 16/16 |

### Blood bbench

Bbench ran three warmups and ten samples per command with ABBA ordering. Here `compiler` is the single-worker search. The parallel version appears as `code` and corresponds to `compiler` in the process harness.

| Query | Candidate ms | Blood ms | Ratio | Output | Paired verdict |
| --- | ---: | ---: | ---: | --- | --- |
| `grep_regex` | 31.69 | 74.93 | 2.364× | pipe | Faster |
| `jq_array` | 17.35 | 59.87 | 3.451× | pipe | Faster |
| `jq_levels` | 27.57 | 90.37 | 3.277× | pipe | Faster |
| `jq_select` | 15.68 | 94.01 | 5.996× | pipe | Faster |
| `regex_count` | 25.01 | 52.80 | 2.111× | null | Faster |
| `error_latency` | 21.47 | 38.54 | **1.794×** | null | Faster |
| `literal` | 16.09 | 23.99 | **1.491×** | pipe | Faster |
| `tree` | 32.98 | 52.77 | **1.600×** | null | Faster |
| `compiler` | 98.82 | 101.32 | **1.025×** | pipe | Inconclusive |
| `code` | 48.96 | 54.00 | **1.103×** | null | Inconclusive |
| `name` | 34.59 | 49.37 | **1.427×** | null | Inconclusive |
| `rare` | 28.90 | 41.65 | **1.441×** | null | Faster |

The candidate took less time than the preceding build on all four single-file counts that missed 2× in the process suite. The largest median drop was on `error_count`, from 28.54 to 22.52 ms. The new median still exceeded its 17.95 ms budget. The `edge_lines` and `tiny_files` grep medians increased. Four JSON medians also increased despite identical executables.

Bbench classified nine differences as faster and three as inconclusive. The closest comparison was the single-worker compiler search, 98.82 ms against 101.32 ms. It would have to run in 50.66 ms to meet the target on this run.

The separate [directory holdout](pairs.csv) returned **KEEP**. The candidate won 45 of 96 pairs, with a 0.970× wall-time score against the preceding build. The evidence supports keeping the changes experimental.

## Input cost and default parallelism

A separate [16-round control](controls.csv) interleaved a fresh-process input reader with cgrep, Blood and ripgrep on one CPU. For regular files [the reader](../read.c) maps and XORs the bytes. For directories it opens and streams every file. The compiler corpus contains 2,388 files totaling 103,357,273 bytes.

| Query | Input control ms | Candidate ms | Blood ms | Budget for 2× ms |
| --- | ---: | ---: | ---: | ---: |
| `arch_count` | 16.552 | 15.582 | 21.745 | 10.873 |
| `error_count` | 16.578 | 13.569 | 21.565 | 10.783 |
| `literal` | 18.959 | 15.493 | 26.024 | 13.012 |
| `compiler` | 63.082 | 87.111 | 88.176 | 44.088 |

In all four cases the input control exceeded the budget. On the three regular files the candidate even finished faster than this simple XOR sweep. The reader uses different instructions and memory access patterns, so these figures cannot be subtracted to isolate a matching cost. The [standalone input timings](read.csv) and [control program hashes](tools.sha256) are included.

A [supplemental count run](counts.csv) allowed every program to use the entire CPU set and omitted `-j1`. It cleared 2× on two of eight queries. The candidate median was higher than the previous cgrep on six of eight. The parallel count scheduler divides large inputs into smaller regions and can take a different scan path. Those results do not contribute to the main scores.

## Reproduction

Build the [prerequisites](../../README.md#reproduce), including the pinned upstream tools. Keep the executables from [281843c](https://github.com/dwrtz/clean/tree/281843c8ba59c470075d9b3a2026f8fac507ce1d/examples/blood) in `build/incumbent` as `cgrep` and `cjq`. Run these commands serially from `examples/blood` with ripgrep and jq on PATH.

```sh
export COMPARE_BEFORE="$PWD/build/incumbent" PIN_CPU=2 RIVALS=source
make check sanitize test-tune
make equivalence
make trace-predicates
make prove-access
make compare-plain
make check-tree
make diagnose-plain
make require-target RESULTS=build/plain
```

The last command fails for any unrounded ratio below 2. Run `make replay-native` to recheck the saved evidence, or `make require-target RESULTS=lab/native` to enforce the target on this archive. The source-level trace and input diagnostic run separately and contribute no samples to either suite.
