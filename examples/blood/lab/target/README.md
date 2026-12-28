# Can CLean halve the elapsed time on every workload?

| Mode | 20-workload harness at least 2× | Geometric mean | 12 bbench tasks at least 2× | Geometric mean |
| --- | ---: | ---: | ---: | ---: |
| One-off | 13/20 | 2.44× | 5/12 | 1.79× |
| Repeated queries | 20/20 | 3.78× | 12/12 | 4.03× |

In the repeat-search harness, CLean finished first against Blood in 319 of 320 paired rounds. It took at most half the time in 290. A target on medians does not guarantee that speedup on every invocation. The slowest relative results in this mode were `dev_names` at 2.099× in the process harness and `grep_regex` at 2.193× in bbench.

For one-off commands, all JSON workloads cleared 2×. Seven grep workloads in each suite fell short. CLean recorded lower medians on 20 of 20 tasks in the process harness and 10 of 12 in bbench. On the two remaining bbench tasks, Blood had lower medians for both single-core and parallel `pub fn`. Bbench classified those comparisons as inconclusive.

## Results across the four changes

Each pass ran every task. The first three commits retain their raw timing logs, including all missed thresholds. Each used a newly built cgrep and the same cjq executable.

| Indexed comparison | [Initial](https://github.com/dwrtz/clean/tree/c87769e9065207aea97a177616d6602dd9ef35c1/examples/blood/lab/target) | [Numeric suffixes](https://github.com/dwrtz/clean/tree/a0474b852795d89cc0be0e424bcf1044d359e0a6/examples/blood/lab/target) | [Two-sided probes](https://github.com/dwrtz/clean/tree/d9d124ce228809c69ef5bcb0265674a6a929114b/examples/blood/lab/target) | Adaptive |
| --- | ---: | ---: | ---: | ---: |
| Process harness ≥2× | 20/20 | 18/20 | 19/20 | 20/20 |
| bbench ≥2× | 10/12 | 11/12 | 11/12 | 12/12 |
| Regular log, process harness | 2.028× | 2.954× | 1.934× | 2.447× |
| Regular log, bbench | 2.971× | 3.083× | 1.713× | 2.193× |
| Variable-width log, pipe | 2.712× | 1.993× | 2.910× | 3.317× |
| Parallel pub fn, pipe | 2.253× | 1.393× | 2.786× | 2.390× |
| Parallel pub fn, null | 1.808× | 1.768× | 2.230× | 2.379× |
| Error latency count | 1.948× | 5.938× | 2.606× | 4.480× |

The first change added the index, live watches and dense SIMD count path. The second exploited common numeric context and packed the lengths of short lines with the text. The third used digit probes on both sides of a gap for line output and changed how cgrep faults in the line-location table and transfers bulk output. The fourth switched back to the linear scan when the candidate lists on the left are large. These are separate runs on a shared VM. Comparing the ratios alone cannot isolate the effect of any individual change.

In the final indexed pass, bbench classified CLean as faster on all twelve tasks. The parallel `pub fn` search took 18.20 ms versus 43.50 ms in the process harness and 11.92 ms versus 28.37 ms in bbench. In the same process-harness run the index path had a lower median than direct cgrep on ten of twelve grep tasks. `dense_count` and `log_regex` ran the contiguous scanner and were slightly slower with an index open. Cjq passed the threshold without any change to its executable.

## Which comparison to use

**One-off work** uses the [plain run](plain/samples.csv). Cgrep opens the live files without an index. Blood runs with its search cache disabled. This is the direct continuation of the earlier challenge. The before column in the raw process results uses the [preceding revision](https://github.com/dwrtz/clean/commit/a179e3c9c66fbb2156fabeb36017810ad0a1cf62).

**Repeated queries** use the [indexed run](indexed/samples.csv). Cgrep builds a positional index without a query for each of five inputs. The tree searches also inherit Linux file-change notifications. Blood's `bgrep --cache` learns fragments while executing queries. We gave it all the timed tree patterns before measuring, checked the [generation sizes and populated slots](indexed/warm.csv) and left its cache enabled throughout. This version of Blood caches directory searches. It has no equivalent positional index for the single-file tasks. For this experiment the before column runs the **same cgrep binary** without its index. Both sets use unmodified cjq and bjq. All timing runs start new processes with warm OS file caches.

The 20-workload [process harness](../measure.c) runs 16 rounds with two warmups. The 12-workload [Blood runner](../../bench.sh) uses three warmups, ten samples per executable and ABBA order. The suites overlap. They differ in their use of CPU pinning, process launch and the output sink. Neither suite excludes the time to produce output. The process harness drains a pipe and compares every invocation to rg or jq. The other checks parity and pinned output digests before using pipes or the null device. Both sort directory output for comparison only, retaining duplicate lines.

All ratios below divide the corresponding raw Blood and CLean wall-time medians. The threshold compares the unrounded values. It is a descriptive target on a shared VM. A barely passing margin can easily move across the line on a repeat. The bbench verdict estimates a separate paired comparison and does not test the 2× threshold.

## Process harness

Bold ratios missed 2×. The two Blood columns come from separate runs.

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 11.68 | 42.00 | 3.596× | 9.78 | 57.09 | 5.837× |
| `dev_names` | 10.67 | 14.83 | **1.390×** | 10.21 | 21.42 | 2.099× |
| `arch_count` | 11.49 | 15.49 | **1.348×** | 8.30 | 27.90 | 3.361× |
| `lib_count` | 15.11 | 18.68 | **1.236×** | 5.00 | 37.31 | 7.469× |
| `edge_lines` | 31.21 | 84.25 | 2.700× | 32.87 | 109.02 | 3.317× |
| `dense_count` | 14.90 | 139.29 | 9.346× | 27.48 | 237.48 | 8.642× |
| `error_count` | 11.73 | 14.07 | **1.200×** | 4.65 | 21.22 | 4.567× |
| `big_packages` | 10.66 | 28.39 | 2.665× | 13.71 | 39.15 | 2.856× |
| `package_fields` | 16.85 | 40.14 | 2.382× | 16.51 | 50.19 | 3.040× |
| `sections` | 8.16 | 30.22 | 3.704× | 13.74 | 42.66 | 3.105× |
| `slow_nodes` | 11.35 | 39.77 | 3.505× | 10.98 | 45.76 | 4.170× |
| `sensor_fields` | 18.85 | 58.44 | 3.101× | 14.72 | 57.12 | 3.879× |
| `log_regex` | 16.18 | 43.15 | 2.667× | 21.49 | 52.59 | 2.447× |
| `array_filter` | 12.00 | 42.65 | 3.555× | 11.84 | 47.07 | 3.974× |
| `log_count` | 11.64 | 28.21 | 2.423× | 11.33 | 32.11 | 2.835× |
| `json_levels` | 12.44 | 52.02 | 4.181× | 11.71 | 47.91 | 4.090× |
| `json_select` | 15.75 | 83.48 | 5.300× | 15.17 | 63.14 | 4.162× |
| `tiny_files` | 28.99 | 46.38 | **1.600×** | 5.03 | 19.23 | 3.822× |
| `compiler` | 63.64 | 66.50 | **1.045×** | 18.20 | 43.50 | 2.390× |
| `rare` | 45.98 | 47.83 | **1.040×** | 5.31 | 24.60 | 4.634× |

## Blood’s bbench

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | 21.82 | 54.16 | 2.483× | 23.47 | 51.48 | 2.193× |
| `jq_array` | 12.09 | 45.60 | 3.771× | 12.39 | 44.21 | 3.567× |
| `jq_levels` | 17.59 | 67.06 | 3.813× | 16.31 | 69.16 | 4.240× |
| `jq_select` | 19.58 | 74.79 | 3.819× | 17.13 | 61.55 | 3.593× |
| `regex_count` | 15.82 | 35.03 | 2.214× | 11.91 | 28.84 | 2.420× |
| `error_latency` | 13.28 | 25.50 | **1.920×** | 4.20 | 18.81 | 4.480× |
| `literal` | 12.24 | 16.89 | **1.380×** | 2.99 | 14.82 | 4.959× |
| `tree` | 25.68 | 34.30 | **1.335×** | 5.26 | 15.14 | 2.879× |
| `compiler` | 77.76 | 77.35 | **0.995×** | 8.29 | 55.67 | 6.712× |
| `code` | 77.40 | 57.29 | **0.740×** | 11.92 | 28.37 | 2.379× |
| `name` | 50.13 | 67.40 | **1.344×** | 3.07 | 29.79 | 9.706× |
| `rare` | 37.12 | 39.23 | **1.057×** | 5.31 | 34.51 | 6.502× |

¹ The repeated run enables Blood’s own grep cache. JSON commands are identical across modes. `compiler` in the process harness is parallel. The corresponding parallel bbench task is `code`. In bbench, `compiler` pins a single core.

A separate [four-query check of uncached tree searches](plain/pairs.csv) compared against a179e3c. The advisory rule returned **PROMOTE** with a 1.031× overall wall-time ratio, 1.074× CPU ratio and 54/96 paired wins. This check measures changes relative to the previous CLean release. It uses a different threshold from the 2× Blood comparison. The compiler recipes stayed the same throughout.

## What it costs to repeat a search

Cgrep took **18.22 s** to build five indexes totaling **1.19 GB**. Registering watches and validating both trees added **232.5 ms**. Blood built much smaller caches while executing its first searches. See [setup times](indexed/setup.csv) and [warmed directory cache sizes](indexed/warm.csv). Setup uses elapsed shell time through close, without a storage durability barrier. The steady-state ratios exclude this preparation for both tools.

| Input | Build ms | Index MB | Workload | Queries to break even | Queries to reach 2× |
| --- | ---: | ---: | --- | ---: | ---: |
| Packages | 3791.4 | 235.6 | `dependencies` | 81 | 203 |
| Packages | 3791.4 | 235.6 | `dev_names` | 338 | 7502 |
| Packages | 3791.4 | 235.6 | `arch_count` | 194 | 672 |
| Packages | 3791.4 | 235.6 | `lib_count` | 118 | 278 |
| edge.log | 2659.6 | 228.5 | `edge_lines` | 35 | 123 |
| edge.log | 2659.6 | 228.5 | `dense_count` | 13 | 30 |
| edge.log | 2659.6 | 228.5 | `error_count` | 161 | 446 |
| log50m.txt | 2634.0 | 201.5 | `log_regex` | 85 | 549 |
| log50m.txt | 2634.0 | 201.5 | `log_count` | 127 | 558 |
| tree | 188.2 | 5.6 | `tiny_files` | 30 | 92 |
| compiler | 8948.6 | 517.7 | `compiler` | 363 | 2587 |
| compiler | 8948.6 | 517.7 | `rare` | 476 | 1314 |

These are estimates for repeating each query in isolation, based on process-harness medians. For setup time `S`, warm Blood time `B` and CLean time `C`, the number of queries to reach a factor `f` is `ceil(S / (B/f − C))` when the denominator is positive. This charges all watch setup to either tree, ignores Blood’s first-use overhead and assumes a stable input. Queries on the same input can share the index. An edit that invalidates it resets the calculation. Direct scanning is generally cheaper for a single grep. The adaptive path can also choose to scan even when an index exists.

## How the search works

Ordinary cgrep still reads input directly. A runtime AVX-512BW check enables wider comparisons for dense decimal counts while retaining the AVX2 implementation. On broad directory counts, worker threads try to unshare the file descriptor table before opening large groups of files. The optimization is optional and workers continue normally if the kernel declines it.

[The index builder](../../index.h) uses a counting sort over printable byte triples within each line. Each posting identifies a row and byte column. The common case occupies one word. An escape handles wide columns or large row numbers. Numbered directory searches also need the original lines. The builder packs those lines by a hash of the first six non-indent bytes, retaining a map to their original row numbers. This improves locality when many matches share a leading token. The second pass stores the common row length in the first byte of each packed record, with an escape to the line table for long rows. This saves a separate lookup for most hits. Indexing duplicates directory contents and can require several times the source size in disk space and temporary memory.

The query planner intersects ordered lists with the offsets needed to cover the literal, starting with the smallest encoded list. A final overlapping triple covers the tail. The search counts each row once and requires a second literal to begin after the first one finishes on that row. Sparse literal prefixes can drive a native suffix check. Unselective or unsupported plans within the accepted pattern language use the byte scanner or a scan of the packed rows. For digit-ending triples in a single file, the builder also records up to four preceding bytes common to every occurrence and the minimum number of following digits. For example, if every `s=8` is preceded by `m` and followed by at least two digits, that list represents exactly the positions of `ms=8[0-9]{2}` after a one-byte shift. Otherwise the search checks the original rows. When the left piece also has a restricted leading digit, the line-output path merges up to four candidate lists. It verifies the left piece against the input before committing the row. To avoid walking long lists for a dense prefix, cgrep also uses the contiguous scan when the left candidate lists contain more than half as many 32-bit words as there are input rows. The planner decides before inspecting any candidates. Two-sided decimal counts retain the original SIMD scan, which avoids gathering lines. A vectorized count handles runs of short postings. For a large set of candidate rows cgrep asks Linux to fault in the line-location table once. For large outputs it can request a pipe capacity of up to 1 MiB, subject to kernel limits. Timed commands still produce complete output to the same sink. Large mapped outputs can transfer private pages into a pipe with `vmsplice`. The code unmaps submitted pages without reusing them, and falls back to `write` on other sinks.

[CLean's nine new Lean theorems](../../Index.lean) cover triple selection and bounds, key range and injectivity, literal reconstruction from exact postings, monotone cursors and the same-line pair rule. The implementation assumes the builder produced correct lists. The additional decimal context test is covered by differential tests. The binary format, filesystem semantics, notification handling, SIMD, memory mapping, output and GCC code generation are outside these proofs. [Differential tests](../../test-index.sh) exercise boundaries, long and repeated lines, unsupported cases, corrupted headers, mismatched inputs, stale indexes and invalidation across child processes.

## Use on a local tree

Run these examples from `examples/blood` after building the tools and corpus. Choose a fresh destination outside the input. Existing index files are never overwritten.

```sh
tmp=$(mktemp -d)
build/cgrep --build-index build/corpus/tree "$tmp/files.idx"
build/cgrep --index "$tmp/files.idx" --strict-fast -c NEEDLE_A build/corpus/tree
build/cgrep --watch-index "$tmp/files.idx" build/corpus/tree -- \
  sh -ec '
    for term in NEEDLE_A NEEDLE_B; do
      "$1" --index "$2" --watched -n "$term" "$3" || test "$?" = 1
    done
  ' sh build/cgrep "$tmp/files.idx" build/corpus/tree
```

Without `--watched`, queries compare the live device, inode, size, nanosecond mtime and ctime for the file or every directory and member. They reject stale metadata before output. With `--watch-index`, cgrep registers the index, all directories and every regular file with inotify, validates the full tree, then execs the supplied command. A watched query checks the root identity and inherited event queue. The first queued event invalidates the entire session, including on overflow. No process drains the queue. No background search service remains. A stale index, missing watch, unsupported input or setup error exits 2. Rebuild to a fresh destination after changes. Exit 1 means no match.

Use only trusted private indexes and trusted child commands on a stable local Linux filesystem. The index is a local ABI file with source data and structural checks, without full content authentication. The input limit is 2 GiB minus one byte, with additional 32-bit limits on path and posting storage. Watched mode requires sufficient inotify capacity, procfs and inherited descriptors. It assumes no unreported writes such as changes through shared memory mappings, remote filesystems or mount replacement. It cannot guarantee a transactional view during concurrent edits.

## Reproduce

```sh
make replay-target
make require-target RESULTS=lab/target/plain
make require-target RESULTS=lab/target/indexed
```

Replay checks the manifests, executable hashes across runners, command modes, sample structure, output digests and medians. The two `require-target` commands deliberately return nonzero if **any** workload is below 2×.

For fresh runs follow [the build steps](../../README.md#reproduce) and run `make upstream`. Use the same `PIN_CPU` for all runs. The plain comparison below uses previously saved binaries as described in [the directory experiment](../trees/README.md#reproduction).

```sh
make compare-indexed
make require-target RESULTS=build/indexed
make compare-plain COMPARE_BEFORE="$PWD/build/incumbent"
make require-target RESULTS=build/plain
make check-tree COMPARE_BEFORE="$PWD/build/incumbent"
make sanitize test-tune
```

Each indexed job gets a new directory under `build/` and a private Blood cache. The `build/indexed` link points at the latest completed receipts. Raw indexes are local build products. Allow space for the corpus, indexes and any earlier runs. `sh lab/index.sh --smoke` performs setup and process-harness warmups only.
