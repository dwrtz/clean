# Can CLean halve the elapsed time on every workload?

| Mode | 20-workload harness at least 2× | Geometric mean | 12 bbench tasks at least 2× | Geometric mean |
| --- | ---: | ---: | ---: | ---: |
| One-off | 13/20 | 2.41× | 6/12 | 1.97× |
| Repeated queries | 20/20 | 3.75× | 10/12 | 3.59× |

In the repeat-search harness, CLean finished first against Blood in 315 of 320 paired rounds. It took at most half the time in 285. A target on medians does not guarantee that speedup on every invocation. The slowest relative results in this mode were `log_regex` at 2.028× in the process harness and `code` at 1.808× in bbench.

Blood’s runner found two repeat-search misses, `error_latency` at 1.948× and `code` at 1.808×. The one-off runner recorded a small loss on single-core `compiler`.

## Which comparison to use

**One-off work** uses the [plain run](plain/samples.csv). Cgrep opens the live files without an index. Blood runs with its search cache disabled. This is the direct continuation of the earlier challenge. The before column in the raw process results uses the [preceding revision](https://github.com/dwrtz/clean/commit/a179e3c9c66fbb2156fabeb36017810ad0a1cf62).

**Repeated queries** use the [indexed run](indexed/samples.csv). Cgrep builds a positional index without a query for each of five inputs. The tree searches also inherit Linux file-change notifications. Blood's `bgrep --cache` learns fragments while executing queries. We gave it all the timed tree patterns before measuring, checked the [generation sizes and populated slots](indexed/warm.csv) and left its cache enabled throughout. This version of Blood caches directory searches. It has no equivalent positional index for the single-file tasks. For this experiment the before column runs the **same cgrep binary** without its index. Both sets use unmodified cjq and bjq. All timing runs start new processes with warm OS file caches.

The 20-workload [process harness](../measure.c) runs 16 rounds with two warmups. The 12-workload [Blood runner](../../bench.sh) uses three warmups, ten samples per executable and ABBA order. The suites overlap. They differ in their use of CPU pinning, process launch and the output sink. Neither suite excludes the time to produce output. The process harness drains a pipe and compares every invocation to rg or jq. The other checks parity and pinned output digests before using pipes or the null device. Both sort directory output for comparison only, retaining duplicate lines.

All ratios below divide the corresponding raw Blood and CLean wall-time medians. The threshold compares the unrounded values. It is a descriptive target on a shared VM. A barely passing margin can easily move across the line on a repeat. The bbench verdict estimates a separate paired comparison and does not test the 2× threshold.

## Process harness

Bold ratios missed 2×. The two Blood columns come from separate runs.

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 14.65 | 45.94 | 3.137× | 7.55 | 47.59 | 6.301× |
| `dev_names` | 17.39 | 26.54 | **1.527×** | 8.25 | 25.63 | 3.107× |
| `arch_count` | 12.23 | 18.12 | **1.482×** | 4.98 | 16.52 | 3.318× |
| `lib_count` | 15.48 | 21.19 | **1.369×** | 3.80 | 21.73 | 5.722× |
| `edge_lines` | 33.62 | 77.03 | 2.292× | 37.21 | 100.91 | 2.712× |
| `dense_count` | 18.55 | 159.80 | 8.615× | 21.91 | 182.16 | 8.312× |
| `error_count` | 20.00 | 20.89 | **1.045×** | 3.74 | 24.77 | 6.629× |
| `big_packages` | 16.16 | 35.51 | 2.198× | 13.89 | 36.03 | 2.594× |
| `package_fields` | 15.37 | 45.36 | 2.951× | 19.57 | 45.38 | 2.320× |
| `sections` | 12.78 | 54.82 | 4.288× | 9.40 | 34.40 | 3.659× |
| `slow_nodes` | 11.52 | 43.15 | 3.746× | 14.10 | 42.88 | 3.041× |
| `sensor_fields` | 22.60 | 58.78 | 2.600× | 14.14 | 52.91 | 3.741× |
| `log_regex` | 28.91 | 87.91 | 3.041× | 30.87 | 62.61 | 2.028× |
| `array_filter` | 14.40 | 48.86 | 3.393× | 13.58 | 57.33 | 4.222× |
| `log_count` | 13.23 | 34.32 | 2.593× | 15.47 | 36.50 | 2.360× |
| `json_levels` | 20.34 | 65.69 | 3.230× | 16.08 | 70.25 | 4.369× |
| `json_select` | 19.22 | 73.24 | 3.810× | 15.96 | 88.17 | 5.523× |
| `tiny_files` | 32.92 | 60.47 | **1.837×** | 5.68 | 22.89 | 4.034× |
| `compiler` | 68.03 | 75.13 | **1.104×** | 23.99 | 54.05 | 2.253× |
| `rare` | 48.45 | 56.77 | **1.172×** | 5.65 | 28.13 | 4.983× |

## Blood’s bbench

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | 23.44 | 62.51 | 2.667× | 19.52 | 58.01 | 2.971× |
| `jq_array` | 16.92 | 53.10 | 3.139× | 14.23 | 53.61 | 3.767× |
| `jq_levels` | 18.68 | 65.61 | 3.513× | 16.24 | 54.40 | 3.350× |
| `jq_select` | 20.16 | 87.11 | 4.321× | 18.43 | 70.42 | 3.821× |
| `regex_count` | 16.02 | 46.69 | 2.914× | 14.13 | 35.91 | 2.542× |
| `error_latency` | 20.55 | 30.56 | **1.487×** | 11.26 | 21.94 | **1.948×** |
| `literal` | 16.37 | 24.85 | **1.518×** | 4.95 | 17.75 | 3.589× |
| `tree` | 34.09 | 69.44 | 2.037× | 5.53 | 23.83 | 4.310× |
| `compiler` | 139.76 | 138.59 | **0.992×** | 14.66 | 57.05 | 3.893× |
| `code` | 54.69 | 60.84 | **1.113×** | 20.55 | 37.15 | **1.808×** |
| `name` | 46.75 | 62.95 | **1.347×** | 5.71 | 30.68 | 5.375× |
| `rare` | 42.12 | 57.11 | **1.356×** | 2.50 | 27.58 | 11.020× |

¹ The repeated run enables Blood’s own grep cache. JSON commands are identical across modes. `compiler` in the process harness is parallel. The corresponding parallel bbench task is `code`. In bbench, `compiler` pins a single core.

The separate [four-query uncached tree comparison](plain/pairs.csv) returned **KEEP**. The candidate had a 1.062× overall wall-time gain and a 1.016× CPU gain, with 52/96 paired wins. The existing tuning policy requires 53. The default compiler recipes are unchanged. This advisory check does not establish a broad speedup for uncached directory searches.

## What it costs to repeat a search

Cgrep took **13.51 s** to build five indexes totaling **1.19 GB**. Registering watches and validating both trees added **78.2 ms**. Blood built much smaller caches while executing its first searches. See [setup times](indexed/setup.csv) and [warmed directory cache sizes](indexed/warm.csv). Setup uses elapsed shell time through close, without a storage durability barrier. The steady-state ratios exclude this preparation for both tools.

| Input | Build ms | Index MB | Example | Queries to recover setup vs warm Blood |
| --- | ---: | ---: | --- | ---: |
| Packages | 3018.3 | 235.0 | `lib_count` | 169 |
| edge.log | 1413.5 | 227.9 | `error_count` | 68 |
| log50m.txt | 2044.7 | 200.8 | `log_count` | 98 |
| tree | 168.3 | 5.6 | `tiny_files` | 15 |
| compiler | 6864.9 | 515.8 | `compiler` | 231 |

These estimates divide setup time by the saving per query in the process harness and round up. They charge the full shared watch setup to either tree, ignore Blood’s first-use overhead and assume a stable input and representative medians. An edit that invalidates the index resets that calculation. A one-off grep is generally cheaper without the index.

## How the search works

Ordinary cgrep still reads input directly. A runtime AVX-512BW check enables wider comparisons for dense decimal counts while retaining the AVX2 implementation. On broad directory counts, worker threads try to unshare the file descriptor table before opening large groups of files. The optimization is optional and workers continue normally if the kernel declines it.

[The index builder](../../index.h) uses a counting sort over printable byte triples within each line. Each posting identifies a row and byte column. The common case occupies one word. An escape handles wide columns or large row numbers. Numbered directory searches also need the original lines. The builder packs those lines by a hash of the first six non-indent bytes, retaining a map to their original row numbers. This improves locality when many matches share a leading token. Indexing duplicates directory contents and can require several times the source size in disk space and temporary memory.

The query planner intersects ordered lists with the offsets needed to cover the literal, starting with the smallest encoded list. A final overlapping triple covers the tail. The search counts each row once and requires a second literal to begin after the first one finishes on that row. Sparse literal prefixes can drive a native suffix check. Unselective or unsupported plans within the accepted pattern language use the byte scanner or a scan of the packed rows. A vectorized count handles runs of short postings. Large tree outputs can transfer private pages into a pipe with `vmsplice`. The code unmaps submitted pages without reusing them, and falls back to `write` on other sinks.

[CLean's nine new Lean theorems](../../Index.lean) cover triple selection and bounds, key range and injectivity, literal reconstruction from exact postings, monotone cursors and the same-line pair rule. The implementation assumes the builder produced correct lists. The binary format, filesystem semantics, notification handling, SIMD, memory mapping, output and GCC code generation are outside these proofs. [Differential tests](../../test-index.sh) exercise boundaries, long and repeated lines, unsupported cases, corrupted headers, mismatched inputs, stale indexes and invalidation across child processes.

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
