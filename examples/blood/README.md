# CLean on Blood’s grep and jq workloads

Two C17 programs run the [Blood homepage](https://blood-lang.org/) search and filter tasks. They compile the pattern or query from the command line on each invocation. The default commands read their inputs directly. A separate opt-in cgrep mode builds a positional index for repeated searches. Neither mode stores query results. These are specialized command-line tools. Both accept a range of inputs within the profiles below.

## Single-file counts

[The streaming experiment](lab/stream/README.md) compares a contiguous AVX-512 scan with the previous scanner, checks four new queries and measures input access separately. Both benchmark suites use fresh processes and direct file access. Run `make replay-stream` to recompute the measurements.

## Direct directory traversal

[The file sharing experiment](lab/steal/README.md) measures how much time goes into file access, how often idle workers take files from other workers and how that changes elapsed time and CPU usage. The candidate improved the uneven synthetic tree and regressed on all three original process-harness directory searches. The holdouts voted to keep the previous build. Run `make replay-steal` to check the archived results.

[The directory experiment](lab/walk/README.md) measures how much work the walker does before launching workers, compares both builds with Blood on the original suites and adds two whole-corpus searches. Use `make replay-walk` to check the saved results.

## Independent counts on one live file

Use `--counts` when several patterns are known before the command starts. Cgrep opens the file once and works on one chunk at a time. Every pattern sees the same rows. The results are independent, so a row can count toward several patterns.

```sh
build/cgrep --counts -j1 'Package: lib.*dev' 'Architecture: ' lib -- build/independent/Packages
```

Use one or more patterns followed by `--` and the regular file. The command writes a decimal count per pattern in order, including duplicates and zeroes. It returns 0 if any pattern matches, 1 if all miss, and 2 for invalid input. It accepts the fast pattern grammar below and always uses one worker. The optional `-j1` goes immediately after `--counts`. To search for the literal `-j1` in the first position, provide the worker flag first. The mode has no fallback or persistent state.

[The live-input experiment](lab/grouped/README.md) measures the original workloads and the additional grouped counts separately. Use `make replay-groups` to check the saved results.

## Generated C and direct search

[The native-code experiment](lab/native/README.md) compares complete executables built with either generated or handwritten predicates. With GCC 14.2 and the default profile training, the two builds were byte-identical for each tool. It also measures the effect of interleaved single-worker counts and streaming directory traversal, and checks which workloads reach the generated code. Run `make replay-native` to inspect the samples and audit results.

## One-off search experiment at 281843c

[Direct search results and raw samples](lab/direct/README.md) cover the original tasks with no indexes or search caches. This candidate recorded lower medians than Blood on all 20 process-harness workloads and all 12 bbench tasks. It reached 2× on 13/20 and 5/12, respectively. The separate 96-pair tree test recommended keeping the prior build. Run `make replay-direct` to reproduce the comparison from saved samples. Run `make require-target RESULTS=lab/direct` to fail on any miss.

## A per-workload 2× target at c024b2c

For repeated searches with setup excluded, CLean took at most half of Blood’s median time on **20/20 process-harness workloads** and **12/12 bbench tasks**. The suites overlap. The five cgrep indexes took 18.22 seconds to build and used 1.19 GB. The one-off runs cleared the same threshold on **13/20** and **5/12**. All JSON commands used the previous cjq executable.

[The indexed comparison](lab/target/README.md) evaluates each command on its own against locally built Blood. It separates ordinary runs from repeated searches with preparation enabled for both search tools. Both suites include the same JSON programs in each mode. Use `make replay-target` to check the receipts, including the cases that missed 2×. Use `make require-target RESULTS=lab/target/plain` or `make require-target RESULTS=lab/target/indexed` to make any miss fail the command.

## Agent-directed directory optimization

[The follow-up directory experiment](lab/trees/README.md) changed cgrep's scanning and work distribution. With the same 20-workload process harness and source-built Blood, the aligned build recorded 20 lower medians and won 300/320 paired rounds. The geometric mean speedup was 2.45×. The narrowest margin, 0.8% on parallel `pub fn`, was within the observed variation. Five of the seven independent single-file grep workloads had higher medians than the preceding cgrep release.

Blood’s own runner also recorded lower medians on all twelve workloads. It classified nine as faster and three as inconclusive. The two suites overlap.

Run `make -C examples/blood replay-tree` to check both rounds, including Blood’s separate benchmark runner. [Reproduction steps](lab/trees/README.md#reproduction) show how to compare an agent's changes with saved executables on new queries.

## Automatic optimization at bff546c

[The tuning experiment](tune/README.md) searches C implementations and GCC settings. It checks strict-mode outputs against ripgrep and jq and uses a CLean-verified rule to choose between a finalist and the incumbent on separate workloads.

```sh
make -C examples/blood tune
make -C examples/blood replay-tune
```

The second search selected profile-guided builds for both programs. The [broader evaluation](tune/README.md#broader-evaluation) improved 16 of 20 workloads over the previous release. The geometric mean speedups were 1.09× for cgrep and 1.05× for cjq. Two package queries regressed. The ordinary build generates training data locally and uses the [selected recipes](tune/defaults). Set `PIN_CPU` to an allowed CPU if CPU 2 is unavailable.

## Independent measurements at 6b00b58

[The follow-up experiment](lab/README.md) compares the optimized tools with the original CLean commit, rebuilt Blood, and ripgrep or jq. It includes the Debian package index, variable-width logs and JSON exports. Across twelve new workloads, geometric mean speedups were 1.16× over the previous CLean tools and 2.26× over rebuilt Blood. Both parallel compiler searches still favored Blood. Run `make replay` in this directory to recompute the results from the captured samples. Use `make compare` to measure on your machine after building the upstream tools.

## Original Blood suite results

These measurements belong to [the original implementation](https://github.com/dwrtz/clean/tree/f705adf231f2db045095471a1776ad24c980514f/examples/blood). The commands below time the checkout you run them from.

Both headline workloads were faster on the same machine in two runs. The table shows **median process time** from the longer run, with 30 samples per command. Lower is better. Speedups divide the two medians.

| Workload | CLean | Blood from source | Reference | vs Blood | vs reference |
| --- | ---: | ---: | ---: | ---: | ---: |
| Regex, 50 MB log to a pipe | 20.73 ms | 39.99 ms | rg 81.74 ms | 1.93× | 3.94× |
| Filter 100,000 records and emit IDs | 13.54 ms | 38.75 ms | jq 561.19 ms | 2.86× | 41.45× |

Blood’s runner called both comparisons faster. Its paired speedup estimates were 1.88× for grep (interval 1.74–2.07×) and 3.04× for jq (2.78–3.15×). The [30-run samples](results/confirm/samples.jsonl) use the same [binaries](results/source/binaries.sha256) as the first run.

**Comparison target.** The v0.0.17 receipt identifies a private Blood revision. The public bgrep 0.1.9 and bjq 0.1.2 binaries have matching version strings but different digests. The [release comparison](results/release/samples.jsonl) gave 6.01× and 6.14×. We chose the faster, newer [public source build](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7) as the main comparison. It includes [regex planning for the selective suffix](https://github.com/anomalyco/blood/blob/be7b171416f1bac87becd98a04b8500d7f0d89c7/apps/bgrep/matching_tests.blood#L2744). The rg 14.1.0 and jq 1.7 executables match the published hashes.

These are exploratory measurements on a shared Linux 6.18.64 Intel Xeon Platinum 8370C VM with nine logical CPUs. Load and steal time varied. Blood’s site used a different machine. Its reported milliseconds are excluded from the ratios.

### Full sweep

The [first run](results/source/samples.jsonl) used ten samples per command. Times below are medians in ms. All samples are retained, including a 153 ms cgrep outlier. The last column is bbench’s paired verdict for CLean relative to Blood. Parallel directory searches remain the weak point.

| Workload | CLean | Blood | rg or jq | Verdict |
| --- | ---: | ---: | ---: | --- |
| Log regex, matching lines | 28.27 | 45.42 | 79.90 | Faster |
| Array filter | 13.64 | 40.71 | 577.65 | Faster |
| NDJSON levels | 16.02 | 50.85 | 364.83 | Faster |
| NDJSON filter and project | 16.04 | 46.15 | 432.22 | Faster |
| Log regex, count | 16.31 | 28.08 | 73.88 | Faster |
| Error and latency, count | 15.74 | 20.09 | 23.30 | Faster |
| Literal error, count | 15.27 | 15.45 | 18.08 | Inconclusive |
| 10,000 files, count | 30.40 | 20.51 | 33.16 | Inconclusive |
| Public compiler, `pub fn`, one thread | 61.53 | 53.97 | 78.25 | Inconclusive |
| Public compiler, `pub fn`, parallel | 39.82 | 26.30 | 28.04 | Slower |
| Public compiler, `Lineage`, parallel | 30.67 | 25.89 | 24.33 | Inconclusive |
| Public compiler, `VM_MAX_BYTES`, parallel | 28.06 | 24.91 | 22.08 | Inconclusive |

## Reproduce

From the repository root, [build CLean](../../README.md#quick-start) first. The native wrappers need x86-64-v3 Linux with AVX2, GCC, glibc, GNU Make, coreutils, ripgrep and jq. Tests generate the input offline. Replaying the saved results needs only Make, jq 1.7, awk and sha256sum.

```sh
make -C examples/blood report
make -C examples/blood check
make -C examples/blood sanitize
```

For the timed suite, add curl, tar, dpkg-deb and taskset. The reference run used Blood 0.0.25, Clang and LLD 19.1.7. With those tools on PATH, run the following commands.

```sh
cd examples/blood
# Build bbench, bgrep and bjq from the same pinned upstream checkout.
BLOOD_CC="$(command -v clang)" make challenge
# Run the two primary workloads for 30 trials each with the same source builds.
make confirm
# Repeat against the public Linux release binaries with the same runner.
make suite
sh report.sh build/results/source build/results/confirm build/results/release
```

`BLOOD` can name an absolute path to the Blood compiler. `make upstream` builds just the upstream programs. `make suite RIVALS=source` reuses them. With an existing `bbench`, `make bench BBENCH=/path/to/bbench` runs just the eight generated-data tests against the releases. The four compiler searches require `suite`. Set `PIN_CPU` if CPU 2 is unavailable. Downloads go under `build/` and are SHA-256 checked before extraction. The scripts never install system packages.

To run the two programs directly after `make check`, use

```sh
build/cgrep --strict-fast -j1 'svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}' build/corpus/log50m.txt
build/cjq --strict-fast -r '.[] | select(.status >= 500) | .id' build/corpus/array15m.json
```

## What runs

**Search.** [cgrep.c](cgrep.c) parses one or two fixed-width pieces separated by an optional `.*`. Each piece starts with an ASCII literal and can include decimal classes with fixed repetitions or two-digit alternatives. The planner recognizes digit sets by their values. For example, `[8-9]` and `[89]` produce the same check. The right side of the expression is often more selective. Two shifted AVX2 loads test the first byte and a second byte at 32 positions at once. For `ms=[89]`, folding the low bit turns both possible digits into one comparison. Surviving positions get exact checks. A match needs a valid left piece earlier on the same line. The scanner emits each selected line once, in order. Dense counts can select AVX-512BW at runtime on supported CPUs. It now computes two independent masks per iteration on long inputs. The short-literal count path uses a subtraction with borrow to count matching lines. Two-piece counts sample probe frequencies to choose whether to start from the left or right piece.

The file path expects a stable, regular LF-delimited byte file. It does not transcode BOMs or detect binary files. For counts on files of at least 8 MiB, cgrep can use up to five workers if the process has multiple CPUs available. It picks boundaries at line feeds and scans each region once. Both `-j1` and `-j 1` keep the search on a single worker. On AVX-512BW, plan 3 scans eligible large inputs in order. For literal probes of five or more bytes it compacts nonempty candidate masks over 16 KiB of legal starts and verifies the candidates in order. A three-byte literal count tracks pending matches across consecutive 512-byte groups. The AVX2 path remains available.

[tree.h](tree.h) implements a separate literal directory path for `-c` and `-n`. It reuses directory descriptors and per-worker read buffers. For unsorted parallel searches, the walker looks for a wide directory in the first 16 KiB batch of each directory it visits. Once it finds one, it distributes the remaining files and subtrees across up to six workers. Count and numbered searches use link counts to prioritize up to 256 jobs, then share a bounded queue of nested directories. A directory size of at least 16 KiB or a nearly full directory read enables file sharing. When the queue runs dry, idle workers can take up to four regular files at a time from the back of another worker’s batch. They copy paths before unlocking, so the owner can reuse its buffers. If it finds no wide directory, workers claim batches of four files. Unsorted single-worker searches process files directly during traversal. On AVX-512BW processors the numbered scanner counts LF bytes while checking for NULs and recording candidate positions, then verifies the candidates and formats the matching lines. Workers reuse 32 KiB read buffers, growing only for long lines, and keep output private until all files pass validation. It targets ordinary, stable text trees without ignore rules, user configuration or special files. Default parallel traversal has no ordering guarantee.

**Filtering.** [cjq.c](cjq.c) reads a flat array via `.[]` or a stream of flat records. It learns key order from the first record, validates key prefixes and scalar values on subsequent records, and resolves field references once. It parses numeric values for the comparison and copies selected fields directly from input spans. On regular data the optimized parser validates four rows at a time, field by field. A failed prediction rolls back the batch and switches to scalar parsing. Output stays buffered until the entire input has passed validation, so a late fallback cannot duplicate earlier rows.

The fast path accepts up to 32 unique keys in a consistent order. Values can be unescaped printable ASCII strings, unsigned integers of up to 15 digits, booleans or null. The query may select by `.field >= integer` and return a field or compact object projection. It expects one stable regular file of at most 2 GiB minus one byte. Output must fit in the input size plus one byte. Detected unsupported cases delegate to `jq` or `rg` on PATH unless `--strict-fast` is first. Indexed search always fails closed. Put its `--index FILE` before `--strict-fast`. Strict mode makes rejection exit with status 2 and is mandatory in [bench.sh](bench.sh).

## What CLean checks

[verify.sh](verify.sh) binds the native wrappers and proof inputs to one SHA-256 manifest, runs the public verifier on [project.clean](project.clean) and compares all three scalar C sources with the captured inputs. GCC 14.2 compiled the captured wrappers with `-O3 -march=x86-64-v3` and the generated `Search/checked.c` and `Query/checked.c` included directly. The current defaults add a separate instrumented training build and compile with GCC profile feedback. Cgrep uses partial training so that functions absent from the single-file profile still get normal optimization. FTLC 0.4.28 and Lean 4.24.0 were used for verification.

- [Search.lean](Search.lean) proves the generated unsigned predicates accept exactly decimal pairs 00–15 and triples 800–999. [Prefilter.lean](Prefilter.lean) proves the folded digit check preserves all valid suffixes, the suffix-first model selects exactly the specified lines in order, and legal full batches and tails stay within bounds.
- [Query.lean](Query.lean) and [Projection.lean](Projection.lean) prove exact decimal accumulation on valid spans, agreement with the natural-number comparison, ordered projection for parsed records and bounds for guarded buffer appends with live source spans.
- [Index.lean](Index.lean) proves that printable byte triples have distinct keys, a literal can be reconstructed from the selected triples, and the ordered merge retains future candidates. This assumes exact postings within a row. Index construction, storage, operating-system change detection and vectorized counting remain native code.
- [Tree.lean](Tree.lean) models NUL detection by unsigned minimum, paired scan bounds, suffix compaction, candidate buffer capacity and row numbering within and across blocks. It bounds the leaf table for Linux x86-64 directory records. For a batch of distinct file tokens, it also proves that serialized front and back claims preserve all jobs, that a successful drain preserves output multiplicity, and that private path slots fit and survive disjoint writes. The model assumes the mutex and copy protocol work as specified.
- [Policy.lean](Policy.lean) verifies the four promotion conditions. [Tuning.lean](Tuning.lean) checks the plan definitions used for compilation. The proofs assume correct span and field selection. [Count.lean](Count.lean) additionally proves the short-literal count model, including the carry between blocks, eligibility of suffixes using the incoming borrow, bounds on partition windows and additivity of counts across complete-line regions, bounds for shifted loads and prefetches, the capacity and ordering of the mask buffer, and preservation of visitor state across compacted tiles. The optimized JSON model covers the signed byte tests, probe bounds and input-order commitment of a four-row batch. The native parsers, traversal, intrinsics, OS interfaces, rendering and generated machine code remain outside the proofs. The differential tests exercise those boundaries, including rejected queries, malformed JSON, late fallback, overlaps, read and vector boundaries and missing final newlines. AddressSanitizer and UBSan passed with `ASAN_OPTIONS=detect_leaks=0` here because this sandbox prevents LeakSanitizer from tracing processes.

## Measurement details

The [v0.0.17 CLI suite](https://github.com/anomalyco/blood-benchmarks/blob/0e90979cd3e180ba52350dc0aea21c9154237f90/results/v0.0.17/cli-suite.json) identifies the grep workload as `corpus_log_regex_1t_pipe`. The [CLI comparison](https://github.com/anomalyco/blood-benchmarks/blob/0e90979cd3e180ba52350dc0aea21c9154237f90/results/v0.0.17/film-cli6.json) uses `bjq_array_select`. The C port of the [upstream generator](https://github.com/anomalyco/blood/blob/be7b171416f1bac87becd98a04b8500d7f0d89c7/apps/bdev/bench/cli/corpus.blood) is in [corpus.c](corpus.c) with its [license](LICENSE.corpus).

- All three [file hashes](corpus.sha256) and the tree’s sorted filename hash match the upstream data. The tree’s contents are additionally pinned locally. The optional source searches use 2,388 files from the public [compiler snapshot](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7/compiler). The original 2,016-file compiler snapshot was private.
- Each row compares complete stdout from all three tools and requires exit 0 before timing. Directory comparisons sort lines without deduplicating them. The two primary workloads preserve exact order. The regex output is 28,166 lines (2,835,982 bytes) and its BLAKE3 digest matches the published `d6c83699f71ac82657152fee3c2dcb5704a3e2ac70318f4e01983376875f1900`. The array filter returns 9,867 IDs (58,069 bytes). All three jq [output hashes](outputs.sha256) match the upstream SHA-256 values.
- Blood’s `bbench` 0.1.0 ran three warmups and ten measured invocations per command (30 in the confirmation run) in ABBA order with the epoch lock and parity checking. Single-threaded commands run through `taskset -c 2`, leaving the pipe reader unpinned. The tree count and parallel source searches use default parallelism. Startup, reading, matching, formatting and writing are inside each timed process. The two regex counts and all parallel directory searches write to the null device. Other runs write to a drained pipe. No hardware counters or load cutoff were used.
- [collect.sh](collect.sh) keeps every wall time in nanoseconds, execution sequence, runner configuration, host load, digest, command, median and paired verdict. Full bbench JSON stays under `build/results/`. [report.jq](report.jq) checks the samples and recomputes the medians. The printed ratios divide medians. The final column comes from bbench’s separate paired analysis. An inconclusive verdict means the run did not establish a reliable winner.
