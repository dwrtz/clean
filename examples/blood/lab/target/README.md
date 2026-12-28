# Can CLean halve the elapsed time on every workload?

| Mode | 20-workload harness at least 2× | Geometric mean | 12 bbench tasks at least 2× | Geometric mean |
| --- | ---: | ---: | ---: | ---: |
| One-off | 13/20 | 2.57× | 5/12 | 1.81× |
| Repeated queries | 19/20 | 4.13× | 11/12 | 4.02× |

In the repeat-search harness, CLean finished first against Blood in 316 of 320 paired rounds. It took at most half the time in 276. A target on medians does not guarantee that speedup on every invocation. The slowest relative results in this mode were `log_regex` at 1.934× in the process harness and `grep_regex` at 1.713× in bbench.

## Results across the three changes

Each pass ran every task. The first two commits retain their raw timing logs, including all missed thresholds. Each used a newly built cgrep and the same cjq executable.

| Indexed comparison | [Initial](https://github.com/dwrtz/clean/tree/c87769e9065207aea97a177616d6602dd9ef35c1/examples/blood/lab/target) | [Numeric suffixes](https://github.com/dwrtz/clean/tree/a0474b852795d89cc0be0e424bcf1044d359e0a6/examples/blood/lab/target) | Two-sided probes |
| --- | ---: | ---: | ---: |
| Process harness ≥2× | 20/20 | 18/20 | 19/20 |
| bbench ≥2× | 10/12 | 11/12 | 11/12 |
| Regular log, process harness | 2.028× | 2.954× | 1.934× |
| Regular log, bbench | 2.971× | 3.083× | 1.713× |
| Variable-width log, pipe | 2.712× | 1.993× | 2.910× |
| Parallel pub fn, pipe | 2.253× | 1.393× | 2.786× |
| Parallel pub fn, null | 1.808× | 1.768× | 2.230× |
| Error latency count | 1.948× | 5.938× | 2.606× |

The first change added the index, live watches and dense SIMD count path. The second exploited common numeric context and packed the lengths of short lines with the text. The third used digit probes on both sides of a gap for line output and changed how cgrep faults in the line-location table and transfers bulk output. These are separate runs on a shared VM. Comparing the ratios alone cannot isolate the effect of any individual change.

The only repeat-query task that missed in either runner this time was the regular log regex. Its left-side posting lists were too large to give a speed advantage over scanning.

## Which comparison to use

**One-off work** uses the [plain run](plain/samples.csv). Cgrep opens the live files without an index. Blood runs with its search cache disabled. This is the direct continuation of the earlier challenge. The before column in the raw process results uses the [preceding revision](https://github.com/dwrtz/clean/commit/a179e3c9c66fbb2156fabeb36017810ad0a1cf62).

**Repeated queries** use the [indexed run](indexed/samples.csv). Cgrep builds a positional index without a query for each of five inputs. The tree searches also inherit Linux file-change notifications. Blood's `bgrep --cache` learns fragments while executing queries. We gave it all the timed tree patterns before measuring, checked the [generation sizes and populated slots](indexed/warm.csv) and left its cache enabled throughout. This version of Blood caches directory searches. It has no equivalent positional index for the single-file tasks. For this experiment the before column runs the **same cgrep binary** without its index. Both sets use unmodified cjq and bjq. All timing runs start new processes with warm OS file caches.

The 20-workload [process harness](../measure.c) runs 16 rounds with two warmups. The 12-workload [Blood runner](../../bench.sh) uses three warmups, ten samples per executable and ABBA order. The suites overlap. They differ in their use of CPU pinning, process launch and the output sink. Neither suite excludes the time to produce output. The process harness drains a pipe and compares every invocation to rg or jq. The other checks parity and pinned output digests before using pipes or the null device. Both sort directory output for comparison only, retaining duplicate lines.

All ratios below divide the corresponding raw Blood and CLean wall-time medians. The threshold compares the unrounded values. It is a descriptive target on a shared VM. A barely passing margin can easily move across the line on a repeat. The bbench verdict estimates a separate paired comparison and does not test the 2× threshold.

## Process harness

Bold ratios missed 2×. The two Blood columns come from separate runs.

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dependencies` | 16.86 | 60.10 | 3.565× | 6.36 | 39.59 | 6.227× |
| `dev_names` | 15.30 | 21.37 | **1.396×** | 8.69 | 18.35 | 2.111× |
| `arch_count` | 11.58 | 17.08 | **1.475×** | 8.15 | 21.46 | 2.633× |
| `lib_count` | 10.58 | 15.32 | **1.448×** | 2.17 | 18.02 | 8.293× |
| `edge_lines` | 30.23 | 78.18 | 2.586× | 23.50 | 68.38 | 2.910× |
| `dense_count` | 14.60 | 138.18 | 9.465× | 19.16 | 174.46 | 9.105× |
| `error_count` | 12.14 | 14.08 | **1.159×** | 2.70 | 17.39 | 6.448× |
| `big_packages` | 8.87 | 29.75 | 3.353× | 10.81 | 35.03 | 3.240× |
| `package_fields` | 15.19 | 43.96 | 2.893× | 13.47 | 45.69 | 3.392× |
| `sections` | 11.16 | 36.48 | 3.268× | 8.64 | 34.91 | 4.038× |
| `slow_nodes` | 13.71 | 53.15 | 3.876× | 11.33 | 67.07 | 5.922× |
| `sensor_fields` | 17.58 | 64.77 | 3.685× | 17.17 | 52.21 | 3.040× |
| `log_regex` | 23.81 | 52.34 | 2.198× | 20.73 | 40.09 | **1.934×** |
| `array_filter` | 14.19 | 55.19 | 3.890× | 14.98 | 67.53 | 4.506× |
| `log_count` | 14.94 | 33.72 | 2.257× | 15.44 | 40.06 | 2.595× |
| `json_levels` | 18.38 | 99.22 | 5.399× | 10.87 | 60.17 | 5.536× |
| `json_select` | 15.10 | 76.79 | 5.084× | 14.60 | 87.49 | 5.994× |
| `tiny_files` | 24.49 | 40.01 | **1.634×** | 6.72 | 25.69 | 3.824× |
| `compiler` | 54.16 | 54.44 | **1.005×** | 20.84 | 58.07 | 2.786× |
| `rare` | 39.03 | 53.14 | **1.361×** | 4.36 | 28.70 | 6.584× |

## Blood’s bbench

| Workload | CLean ms | Blood ms | One-off | Indexed CLean ms | Blood ms¹ | Repeat |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | 27.21 | 72.56 | 2.667× | 36.63 | 62.74 | **1.713×** |
| `jq_array` | 21.84 | 74.75 | 3.423× | 13.78 | 46.70 | 3.390× |
| `jq_levels` | 28.08 | 105.13 | 3.744× | 15.12 | 57.34 | 3.791× |
| `jq_select` | 29.03 | 96.44 | 3.321× | 16.02 | 88.63 | 5.534× |
| `regex_count` | 13.43 | 30.32 | 2.257× | 15.31 | 42.04 | 2.746× |
| `error_latency` | 23.96 | 37.72 | **1.574×** | 7.70 | 20.07 | 2.606× |
| `literal` | 16.21 | 18.55 | **1.144×** | 3.56 | 14.87 | 4.182× |
| `tree` | 35.64 | 47.21 | **1.325×** | 4.74 | 24.24 | 5.110× |
| `compiler` | 81.06 | 89.43 | **1.103×** | 11.41 | 63.11 | 5.530× |
| `code` | 63.29 | 76.77 | **1.213×** | 17.42 | 38.84 | 2.230× |
| `name` | 44.69 | 60.21 | **1.347×** | 6.55 | 37.91 | 5.791× |
| `rare` | 49.17 | 56.43 | **1.148×** | 2.51 | 33.76 | 13.441× |

¹ The repeated run enables Blood’s own grep cache. JSON commands are identical across modes. `compiler` in the process harness is parallel. The corresponding parallel bbench task is `code`. In bbench, `compiler` pins a single core.

A separate [four-query check of uncached tree searches](plain/pairs.csv) compared against a179e3c. The advisory rule returned **KEEP** with a 1.006× overall wall-time ratio, 1.038× CPU ratio and 52/96 paired wins. This check measures changes relative to the previous CLean release. It uses a different threshold from the 2× Blood comparison. The compiler recipes stayed the same throughout.

## What it costs to repeat a search

Cgrep took **10.93 s** to build five indexes totaling **1.19 GB**. Registering watches and validating both trees added **82.2 ms**. Blood built much smaller caches while executing its first searches. See [setup times](indexed/setup.csv) and [warmed directory cache sizes](indexed/warm.csv). Setup uses elapsed shell time through close, without a storage durability barrier. The steady-state ratios exclude this preparation for both tools.

| Input | Build ms | Index MB | Example | Queries to recover setup vs warm Blood |
| --- | ---: | ---: | --- | ---: |
| Packages | 2565.6 | 235.6 | `lib_count` | 162 |
| edge.log | 1524.0 | 228.5 | `error_count` | 104 |
| log50m.txt | 1191.8 | 201.5 | `log_count` | 49 |
| tree | 108.3 | 5.6 | `tiny_files` | 11 |
| compiler | 5540.1 | 517.7 | `compiler` | 152 |

These estimates divide setup time by the saving per query in the process harness and round up. They charge the full shared watch setup to either tree, ignore Blood’s first-use overhead and assume a stable input and representative medians. An edit that invalidates the index resets that calculation. A one-off grep is generally cheaper without the index.

## How the search works

Ordinary cgrep still reads input directly. A runtime AVX-512BW check enables wider comparisons for dense decimal counts while retaining the AVX2 implementation. On broad directory counts, worker threads try to unshare the file descriptor table before opening large groups of files. The optimization is optional and workers continue normally if the kernel declines it.

[The index builder](../../index.h) uses a counting sort over printable byte triples within each line. Each posting identifies a row and byte column. The common case occupies one word. An escape handles wide columns or large row numbers. Numbered directory searches also need the original lines. The builder packs those lines by a hash of the first six non-indent bytes, retaining a map to their original row numbers. This improves locality when many matches share a leading token. The second pass stores the common row length in the first byte of each packed record, with an escape to the line table for long rows. This saves a separate lookup for most hits. Indexing duplicates directory contents and can require several times the source size in disk space and temporary memory.

The query planner intersects ordered lists with the offsets needed to cover the literal, starting with the smallest encoded list. A final overlapping triple covers the tail. The search counts each row once and requires a second literal to begin after the first one finishes on that row. Sparse literal prefixes can drive a native suffix check. Unselective or unsupported plans within the accepted pattern language use the byte scanner or a scan of the packed rows. For digit-ending triples in a single file, the builder also records up to four preceding bytes common to every occurrence and the minimum number of following digits. For example, if every `s=8` is preceded by `m` and followed by at least two digits, that list represents exactly the positions of `ms=8[0-9]{2}` after a one-byte shift. Otherwise the search checks the original rows. When the left piece also has a restricted leading digit, the line-output path merges up to four candidate lists. It verifies the left piece against the input before committing the row. Two-sided decimal counts retain the original SIMD scan, which avoids gathering lines. A vectorized count handles runs of short postings. For a large set of candidate rows cgrep asks Linux to fault in the line-location table once. For large outputs it can request a pipe capacity of up to 1 MiB, subject to kernel limits. Timed commands still produce complete output to the same sink. Large mapped outputs can transfer private pages into a pipe with `vmsplice`. The code unmaps submitted pages without reusing them, and falls back to `write` on other sinks.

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
