# Can CLean halve the elapsed time on every workload?

| Mode | 20-workload harness at least 2× | Geometric mean | 12 bbench tasks at least 2× | Geometric mean |
| --- | ---: | ---: | ---: | ---: |
| One-off | 13/20 | 2.58× | 5/12 | 1.88× |
| Repeated queries | 18/20 | 3.54× | 11/12 | 4.18× |

In the repeat-search harness, CLean finished first against Blood in 315 of 320 paired rounds. It took at most half the time in 274. A target on medians does not guarantee that speedup on every invocation. The slowest relative results in this mode were `compiler` at 1.393× in the process harness and `code` at 1.768× in bbench.

The [first indexed pass](https://github.com/dwrtz/clean/tree/c87769e9065207aea97a177616d6602dd9ef35c1/examples/blood/lab/target) cleared all 20 process workloads and missed two in bbench. We changed decimal suffix handling and packed the lengths of short rows with their text, then remeasured both entire suites. These changes concern cgrep. Both rounds used the same cjq executable.

| bbench workload | First pass | Second pass |
| --- | ---: | ---: |
| `error_latency` | 1.948× | 5.938× |
| `code` | 1.808× | 1.768× |

Two process medians missed the target on this pass, including `edge_lines` at 1.993× and parallel `compiler` at 1.393×. The same two queries cleared the target in the first process run. The bbench `code` search still missed it.

## Which comparison to use

**One-off work** uses the [plain run](plain/samples.csv). Cgrep opens the live files without an index. Blood runs with its search cache disabled. This is the direct continuation of the earlier challenge. The before column in the raw process results uses the [preceding revision](https://github.com/dwrtz/clean/commit/a179e3c9c66fbb2156fabeb36017810ad0a1cf62).

**Repeated queries** use the [indexed run](indexed/samples.csv). Cgrep builds a positional index without a query for each of five inputs. The tree searches also inherit Linux file-change notifications. Blood's `bgrep --cache` learns fragments while executing queries. We gave it all the timed tree patterns before measuring, checked the [generation sizes and populated slots](indexed/warm.csv) and left its cache enabled throughout. This version of Blood caches directory searches. It has no equivalent positional index for the single-file tasks. For this experiment the before column runs the **same cgrep binary** without its index. Both sets use unmodified cjq and bjq. All timing runs start new processes with warm OS file caches.

The 20-workload [process harness](../measure.c) runs 16 rounds with two warmups. The 12-workload [Blood runner](../../bench.sh) uses three warmups, ten samples per executable and ABBA order. The suites overlap. They differ in their use of CPU pinning, process launch and the output sink. Neither suite excludes the time to produce output. The process harness drains a pipe and compares every invocation to rg or jq. The other checks parity and pinned output digests before using pipes or the null device. Both sort directory output for comparison only, retaining duplicate lines.

All ratios below divide the corresponding raw Blood and CLean wall-time medians. The threshold compares the unrounded values. It is a descriptive target on a shared VM. A barely passing margin can easily move across the line on a repeat. The bbench verdict estimates a separate paired comparison and does not test the 2× threshold.

## Process harness

Bold ratios missed 2×. The two Blood columns come from separate runs.

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 17.07 | 56.26 | 3.297× | 8.14 | 51.70 | 6.354× |
| `dev_names` | 14.76 | 23.19 | **1.570×** | 7.38 | 16.09 | 2.180× |
| `arch_count` | 12.03 | 17.02 | **1.415×** | 8.51 | 19.01 | 2.234× |
| `lib_count` | 12.56 | 18.85 | **1.501×** | 3.67 | 19.19 | 5.232× |
| `edge_lines` | 25.91 | 75.19 | 2.902× | 60.76 | 121.10 | **1.993×** |
| `dense_count` | 16.50 | 149.26 | 9.045× | 18.75 | 176.39 | 9.406× |
| `error_count` | 16.69 | 16.92 | **1.013×** | 2.15 | 13.92 | 6.486× |
| `big_packages` | 10.65 | 34.74 | 3.263× | 9.88 | 29.38 | 2.973× |
| `package_fields` | 15.23 | 44.77 | 2.939× | 16.38 | 48.15 | 2.940× |
| `sections` | 13.68 | 48.33 | 3.532× | 16.30 | 52.67 | 3.231× |
| `slow_nodes` | 12.51 | 45.57 | 3.642× | 13.72 | 52.10 | 3.796× |
| `sensor_fields` | 18.99 | 59.53 | 3.135× | 17.88 | 67.62 | 3.783× |
| `log_regex` | 17.33 | 50.24 | 2.899× | 18.65 | 55.08 | 2.954× |
| `array_filter` | 14.02 | 54.08 | 3.858× | 18.71 | 71.02 | 3.796× |
| `log_count` | 15.54 | 41.38 | 2.663× | 22.27 | 51.55 | 2.314× |
| `json_levels` | 15.23 | 55.70 | 3.657× | 21.40 | 77.95 | 3.643× |
| `json_select` | 12.39 | 70.03 | 5.653× | 15.69 | 68.42 | 4.361× |
| `tiny_files` | 29.06 | 41.50 | **1.428×** | 5.61 | 22.97 | 4.099× |
| `compiler` | 54.49 | 66.42 | **1.219×** | 31.61 | 44.02 | **1.393×** |
| `rare` | 39.63 | 54.44 | **1.374×** | 5.35 | 26.55 | 4.967× |

## Blood’s bbench

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | 18.77 | 44.66 | 2.379× | 22.77 | 70.20 | 3.083× |
| `jq_array` | 13.64 | 51.83 | 3.800× | 11.26 | 43.78 | 3.889× |
| `jq_levels` | 15.12 | 47.88 | 3.167× | 12.74 | 52.12 | 4.091× |
| `jq_select` | 15.26 | 58.09 | 3.808× | 17.28 | 65.31 | 3.779× |
| `regex_count` | 11.39 | 27.68 | 2.430× | 12.46 | 29.39 | 2.358× |
| `error_latency` | 12.12 | 20.96 | **1.728×** | 5.08 | 30.16 | 5.938× |
| `literal` | 11.54 | 14.69 | **1.273×** | 3.02 | 21.82 | 7.217× |
| `tree` | 20.90 | 35.77 | **1.712×** | 3.39 | 23.17 | 6.842× |
| `compiler` | 80.18 | 75.68 | **0.944×** | 22.08 | 72.76 | 3.295× |
| `code` | 39.28 | 46.68 | **1.188×** | 23.46 | 41.48 | **1.768×** |
| `name` | 30.57 | 44.73 | **1.464×** | 12.75 | 37.65 | 2.954× |
| `rare` | 39.92 | 46.64 | **1.168×** | 2.99 | 37.98 | 12.723× |

¹ The repeated run enables Blood’s own grep cache. JSON commands are identical across modes. `compiler` in the process harness is parallel. The corresponding parallel bbench task is `code`. In bbench, `compiler` pins a single core.

The [four-query uncached tree comparison](plain/pairs.csv) passed the existing promotion rule with a 1.094× overall wall-time gain, a 1.123× CPU gain and 56/96 paired wins. The [prior run](https://github.com/dwrtz/clean/tree/c87769e9065207aea97a177616d6602dd9ef35c1/examples/blood/lab/target) fell short with 52 wins. These small gains varied across runs.

## What it costs to repeat a search

Cgrep took **13.06 s** to build five indexes totaling **1.19 GB**. Registering watches and validating both trees added **113.2 ms**. Blood built much smaller caches while executing its first searches. See [setup times](indexed/setup.csv) and [warmed directory cache sizes](indexed/warm.csv). Setup uses elapsed shell time through close, without a storage durability barrier. The steady-state ratios exclude this preparation for both tools.

| Input | Build ms | Index MB | Example | Queries to recover setup vs warm Blood |
| --- | ---: | ---: | --- | ---: |
| Packages | 3172.3 | 235.6 | `lib_count` | 205 |
| edge.log | 1754.2 | 228.5 | `error_count` | 150 |
| log50m.txt | 2118.0 | 201.5 | `log_count` | 73 |
| tree | 268.3 | 5.6 | `tiny_files` | 22 |
| compiler | 5742.6 | 517.7 | `compiler` | 472 |

These estimates divide setup time by the saving per query in the process harness and round up. They charge the full shared watch setup to either tree, ignore Blood’s first-use overhead and assume a stable input and representative medians. An edit that invalidates the index resets that calculation. A one-off grep is generally cheaper without the index.

## How the search works

Ordinary cgrep still reads input directly. A runtime AVX-512BW check enables wider comparisons for dense decimal counts while retaining the AVX2 implementation. On broad directory counts, worker threads try to unshare the file descriptor table before opening large groups of files. The optimization is optional and workers continue normally if the kernel declines it.

[The index builder](../../index.h) uses a counting sort over printable byte triples within each line. Each posting identifies a row and byte column. The common case occupies one word. An escape handles wide columns or large row numbers. Numbered directory searches also need the original lines. The builder packs those lines by a hash of the first six non-indent bytes, retaining a map to their original row numbers. This improves locality when many matches share a leading token. The second pass stores the common row length in the first byte of each packed record, with an escape to the line table for long rows. This saves a separate lookup for most hits. Indexing duplicates directory contents and can require several times the source size in disk space and temporary memory.

The query planner intersects ordered lists with the offsets needed to cover the literal, starting with the smallest encoded list. A final overlapping triple covers the tail. The search counts each row once and requires a second literal to begin after the first one finishes on that row. Sparse literal prefixes can drive a native suffix check. Unselective or unsupported plans within the accepted pattern language use the byte scanner or a scan of the packed rows. For digit-ending triples in a single file, the builder also records up to four preceding bytes common to every occurrence and the minimum number of following digits. For example, if every `s=8` is preceded by `m` and followed by at least two digits, that list represents exactly the positions of `ms=8[0-9]{2}` after a one-byte shift. Otherwise the search checks the original rows. A vectorized count handles runs of short postings. Large tree outputs can transfer private pages into a pipe with `vmsplice`. The code unmaps submitted pages without reusing them, and falls back to `write` on other sinks.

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
