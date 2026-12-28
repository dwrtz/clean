# Measuring CLean’s search and JSON optimizations

We compared [the first version](https://github.com/dwrtz/clean/commit/f705adf231f2db045095471a1776ad24c980514f) with [the first optimized version](https://github.com/dwrtz/clean/commit/6b00b58f8450c5307ba2a7cd4c36b9b0fb458292). Those two builds used the same compiler, flags and generated C predicates. For the next experiment see [automatic tuning](../tune/README.md). The previous executables rebuilt byte-for-byte. For context the experiment also times [Blood built from source](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7), ripgrep 14.1.0 and jq 1.7. See the [binary hashes and host](results/host.txt).

## Results

The optimized versions had lower median elapsed times on **17 of 20 workloads** compared with the previous CLean version. They finished ahead of rebuilt Blood on 18 of 20, including all twelve new cases. Both parallel compiler searches still favored Blood. The parallel search for public functions also regressed against our previous code.

On the twelve new workloads the geometric mean of the previous-to-current time ratios was **1.16×**. The seven new grep tasks averaged 1.18× and the five new jq tasks 1.14×. The same comparison against Blood gave 1.86× and 2.97× respectively. Each workload has equal weight regardless of its duration. These measurements describe this suite on a shared VM.

Times are medians in milliseconds. Ratios above one favor the optimized build. The final column counts wins over the previous CLean binary within the same round.

| Workload | Before | After | Blood | rg or jq | vs before | vs Blood | Paired wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Debian · SSL dependencies | 17.37 | 18.68 | 45.14 | 44.42 | 0.93× | 2.42× | 7/16 |
| Debian · library development packages | 21.58 | 13.25 | 16.64 | 21.18 | 1.63× | 1.26× | 13/16 |
| Debian · architecture count | 15.02 | 13.24 | 15.45 | 19.03 | 1.13× | 1.17× | 12/16 |
| Debian · lines containing `lib` | 20.33 | 11.74 | 20.61 | 32.12 | 1.73× | 1.76× | 15/16 |
| Edge · service regex | 23.96 | 25.72 | 59.78 | 65.38 | 0.93× | 2.32× | 6/16 |
| Edge · dense regex count | 28.96 | 27.01 | 133.51 | 149.64 | 1.07× | 4.94× | 8/16 |
| Edge · error count | 14.29 | 13.54 | 14.56 | 17.11 | 1.06× | 1.08× | 11/16 |
| Packages · large archives | 10.76 | 9.50 | 24.18 | 265.66 | 1.13× | 2.54× | 11/16 |
| Packages · projected fields | 11.25 | 10.53 | 27.24 | 262.51 | 1.07× | 2.59× | 10/16 |
| Packages · all sections | 9.01 | 7.04 | 22.70 | 166.22 | 1.28× | 3.23× | 14/16 |
| Readings · slow nodes | 15.98 | 14.82 | 52.92 | 356.31 | 1.08× | 3.57× | 11/16 |
| Readings · projected fields | 20.69 | 18.13 | 54.98 | 443.15 | 1.14× | 3.03× | 13/16 |
| Blood · log regex | 20.98 | 17.95 | 39.86 | 72.83 | 1.17× | 2.22× | 13/16 |
| Blood · array filter | 15.99 | 12.67 | 39.76 | 769.98 | 1.26× | 3.14× | 11/16 |
| Blood · regex count | 18.80 | 18.76 | 36.84 | 121.01 | 1.00× | 1.96× | 11/16 |
| Blood · event levels | 23.88 | 18.44 | 64.45 | 463.33 | 1.30× | 3.50× | 12/16 |
| Blood · projected events | 15.62 | 13.37 | 51.87 | 438.73 | 1.17× | 3.88× | 16/16 |
| Blood · 10,000 files | 50.66 | 35.57 | 37.32 | 51.13 | 1.42× | 1.05× | 14/16 |
| Compiler · public functions | 81.31 | 90.59 | 60.97 | 89.58 | 0.90× | 0.67× | 6/16 |
| Compiler · rare identifier | 61.35 | 52.48 | 41.44 | 42.09 | 1.17× | 0.79× | 13/16 |

### Follow-up on search variability

The SSL dependency and edge log searches were about 7% slower in the main run. Both changed direction in a [48-round diagnostic](results/planner.csv). SSL search went from 17.58 to 15.98 ms (34 wins) and edge logs from 44.20 to 40.78 ms (30 wins). We treat both comparisons as uncertain. The package-name improvement held up at 34.95 to 24.41 ms, with 46 wins.

That diagnostic rotated the same before and after versions with two experimental CLean builds, one with a separate forward loop (`split`) and one with no planner (`suffix_only`). The separate loop had mixed results and added duplicate scanning logic. We kept the shared loop. The diagnostic samples are excluded from the main table and averages.

## Independent inputs

The first twelve tests use data outside Blood’s published suite. The [input generator](inputs.c) and [checksums](inputs.sha256) identify the exact bytes. These are engineering workloads used during development. Some were also used for tuning, so they provide no estimate of performance across arbitrary inputs.

- **Debian.** The [Debian 13 amd64 package index](https://snapshot.debian.org/archive/debian/20261125T000000Z/dists/trixie/main/binary-amd64/Packages.xz) contains 56,634,892 uncompressed bytes. We search the unmodified text for OpenSSL dependency lines, library development packages and two literals. We also export all 68,829 packages as an array and as NDJSON with name, section, architecture, archive path and byte size. The JSON cases filter packages of at least 1 MiB, project three fields for packages of at least 64 KiB, or emit every section.
- **Edge logs.** A seeded generator writes 320,000 lines (43,264,950 bytes) including repeated matches, reversed fields, variable line lengths, occasional 2 KiB gaps, mixed CRLF and LF and an unterminated last line. One test prints matching lines using the original service pattern. The other two count a dense regex and an error literal.
- **Readings.** A different JSON layout carries 90,000 records (13,793,854 bytes). Whitespace changes every thirteenth row. A rare selection emits one field. A common selection writes two fields as a compact object.

The final eight tests use the earlier Blood log, JSON, 10,000-file tree and public compiler snapshot. The [workload table in C](measure.c) gives every flag and query. This run drains every command’s stdout through a pipe, including parallel directory searches. Timing conventions differ from [the earlier bbench runs](../README.md). Compare columns within the same run.

## Protocol

The standalone Linux [C runner](measure.c) uses `CLOCK_MONOTONIC_RAW` from immediately before fork until the child exits and its pipe has drained. It also collects user plus system CPU time with `wait4`. The measured path includes process setup, affinity, reading, parsing and output. Single-file commands are bound to CPU 2. The reader can run on another core. Directory searches inherit the host CPU set.

Each workload has a reference pass, two warmups per program and 16 measured rounds. A balanced four-command order gives every program four runs in each position. CLean runs with `--strict-fast` so delegation cannot disguise a miss. Every child must exit successfully. The runner compares every output to the full reference after stopping the clock. Directory outputs are sorted by line without removing duplicates. No sample is discarded. All data fit the page cache and the runner rejects outputs of 16 MiB or more.

The [raw observations](results/samples.csv) retain the run order, wall nanoseconds, CPU microseconds and output byte counts. Ratios divide medians. The paired wins column counts how often the new binary finished faster than its predecessor in the same round. Treat small differences on this shared VM cautiously.

## What changed

- **Search.** AVX2 checks the first and last literal bytes of possible left pieces in parallel. The suffix loop overlaps two groups of 64 starts and bounds its lookahead. For a two-piece count, the planner samples up to 64 KiB of legal starts. When the left probe is substantially rarer, it searches forward from the first complete left piece on a line. [Prefilter.lean](../Prefilter.lean) proves that the earliest complete left piece leaves every eligible right match reachable. For one-to-four-byte literal counts, a bit marks every match and another mask marks newlines. Subtracting the match mask and incoming borrow from the newline mask clears exactly the terminating bits of matching lines. A borrow out records a pending match. [Count.lean](../Count.lean) proves this model for arbitrary widths, its UInt64 instantiation, composition across blocks and bounds for paired probes.
- **Directories.** A wide unsorted root can dispatch whole subtrees to workers. Each worker reuses its path and stages output in a private buffer. Unequal subtrees can leave work unevenly divided. Sorted and narrow roots retain file scheduling.
- **JSON.** One thread handles four consecutive rows column by column to overlap independent loads. Guessed boundaries are checked against actual parsed ends. A mismatch resets output to the batch start and resumes scalar parsing. [Projection.lean](../Projection.lean) checks signed byte classifications, space for a prefix and digit probe, and ordered commitment given correct row decoding.

CLean checks the specified arithmetic, models and generated predicates. The native vector implementation, parser, fallback logic, threads, OS and compiler are outside those proofs. Native differential tests, ASan and UBSan exercise the wrappers. LeakSanitizer was disabled because tracing was unavailable.

## Reproduce

From the repository root on Linux x86-64-v3, replay the saved run with GCC, Make, awk and coreutils.

```sh
make -C examples/blood replay
```

For a fresh measurement, follow the [toolchain setup](../README.md#reproduce). Also install Git and xz. Build CLean at the repository root, then run

```sh
cd examples/blood
BLOOD_CC="$(command -v clang)" make upstream
make compare
```

The baseline needs commit `f705adf231f2db045095471a1776ad24c980514f` in local Git history. The script prints a fetch command for shallow clones. Use `PIN_CPU` to choose another allowed core. The raw data and executable hashes go into `build/measurements/`. The saved run stays unchanged.
