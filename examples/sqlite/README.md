# Tuning SQLite’s text length scan with CLean

This example patches the built-in `length(TEXT)` function in [SQLite 3.55.0](https://www.sqlite.org/2026/sqlite-amalgamation-3550000.zip). The C tuner tries different vector widths and compiler unroll hints. CLean checks the search space before timing, then checks the chosen source against the proof inputs. The timed queries use two complete SQLite libraries and the public SQLite API.

## Apple Silicon

From the repository root on an arm64 Mac with Apple Clang, Lean 4.24.0,
Make, sha256sum, curl, unzip and patch, run

```sh
export LEAN="$(elan which lean)"
make
make -C examples/sqlite -j2 demo sanitize mutations
python3 toolchain/optimize.py examples/sqlite/length/optimize.json --target apple-silicon --budget 210
```

The M4 [demo run](results/apple/sql.csv) used the [NEON patch](results/apple/winner.diff) with 16-byte vectors and
the [tuner](results/apple/tuning.csv) selected an unroll hint of 8. A
separate sanitizer rerun selected 4. Both are in the checked space. The
demo compared stock SQLite 3.55.0 with the selected patch on 113,988 rows
and 482,430 typed cells. Each of four eligible builds passed 219,322
direct cases. macOS leaves the threads unpinned. Both libraries used
Apple Clang 21.0.0, `-O3 -mcpu=native -D_DARWIN_C_SOURCE -DSQLITE_THREADSAFE=1 -fPIC -dynamiclib`.
These are 12 ABBA/BAAB pairs per case. Times are independent medians.

| SQL workload | Stock µs | Patched µs | Median paired speedup |
| --- | ---: | ---: | ---: |
| Source in 8 KiB chunks | 2781.04 | 1300.76 | 2.135× |
| 276,609 source lines | 12112.06 | 10836.70 | 1.115× |
| Multilingual rows | 2960.07 | 888.62 | 3.323× |
| 131,072 strings of 0–15 bytes | 3054.85 | 3134.45 | **0.975×** |
| One bound MiB | 276.96 | 120.55 | 2.298× |
| BLOB control | 27.13 | 27.25 | 0.992× |
| API filter | 175.70 | 85.16 | 2.068× |

Tiny strings regressed even with the original short path. The separate
[source rewrite experiment](../../toolchain/Optimization.md) compared
signed and unsigned high-byte tests inside the kernel. Its holdout voted
KEEP. That decision does not select the SQL patch for deployment.

An independent [M4 rerun](results/apple/recheck/sql.csv) during the
five-byte cgrep trial [selected v16u8 again](results/apple/recheck/tuning.csv)
and reproduced the [same artifact hashes](results/apple/recheck/artifacts.sha256).
All 113,988 rows and 482,430 typed cells matched. The tiny-string
regression persisted across all 12 pairs, with a median speedup of
**0.987×**. The 8 KiB and multilingual cases reached 2.124× and 3.443×.

### Follow-up on the M4

During the [cgrep short-counter experiment](../blood/layout/README.md),
the [tuner](results/apple/v16u2/tuning.csv) selected v16u2. Its patch
differs from the [archived patch](results/apple/winner.diff) only in
the unroll hint, which changed from 8 to 2. The [two library hashes](results/apple/v16u2/artifacts.sha256)
match the previous run. All 113,988 rows and 482,430 typed cells
matched. Each candidate and the sanitized winner passed 219,322
bounded length tests. The verifier rejected the carry, width and
masked-fill mutations.

The [demo](results/apple/v16u2/demo.csv) overlapped a cgrep proof
replay. A [standalone repeat](results/apple/v16u2/standalone.csv)
used the same executables after the other tests ended, with the
[host](results/apple/v16u2/host.txt) about 90% idle beforehand.
The last column records a [new demo](results/apple/v16u4/demo.csv)
during the [directory scheduling experiment](../blood/lab/apple/workers/README.md).
The [tuner](results/apple/v16u4/tuning.csv) selected v16u4. Both
[library hashes](results/apple/v16u4/artifacts.sha256) still matched.
The [checks](results/apple/v16u4/check.txt) passed, including SQL parity,
guard pages, sanitizers and three rejected mutations. The mutation suite
ran alongside this demo. Each entry is the median speedup over 12
ABBA/BAAB pairs.

| Workload | v16u2 demo | v16u2 standalone | v16u4 demo |
| --- | ---: | ---: | ---: |
| 8 KiB chunks | 2.070× | 2.148× | 2.127× |
| Source lines | 1.118× | 1.130× | 1.124× |
| Multilingual | 3.315× | 3.372× | 3.330× |
| 0–15 byte strings | 0.986× | 1.013× | **0.994×** |
| Bound MiB | 2.297× | 2.302× | 2.298× |
| BLOB control | 1.002× | 1.005× | 1.003× |
| API filter | 2.035× | 2.048× | 2.044× |

The short-string case won 3/12, 11/12 and 2/12 pairs with identical
libraries. The earlier regression remains unresolved. These runs
do not change the optimizer decision. After the demo, repeat the SQL
measurement from this directory with

```sh
build/bench ./build/upstream.so ./build/fast.so \
  build/sqlite-amalgamation-3550000/sqlite3.c \
  build/sqlite-amalgamation-3550000/sqlite3.h > build/standalone.csv
```

### SQLite check alongside the M4 directory release

On 2026-12-30 a clean export of `4661072` [selected v16u2](results/apple/overlap/tuning.csv).
All nine [artifact hashes](results/apple/v16u2/artifacts.sha256) matched
the earlier v16u2 build, including the two libraries and release ledger.
The [checks](results/apple/overlap/check.txt) matched 113,988 rows and
482,430 typed cells. All four candidates and the sanitized winner
passed 219,322 bounded cases each. CLean rejected carry, width and
masked-fill mutations.

The [demo](results/apple/overlap/demo.csv) overlapped repository tests.
The [standalone run](results/apple/overlap/standalone.csv) used the same
artifacts after those tests ended, with [86–90% idle](results/apple/overlap/host.txt)
before timing. These are median paired speedups over 12 pairs per case.

| SQL workload | Demo | Standalone |
| --- | ---: | ---: |
| 8 KiB chunks | 1.754× | 2.013× |
| Source lines | 1.079× | 1.099× |
| Multilingual | 2.492× | 3.335× |
| 0–15 byte strings | **0.989×** | **0.963×** |
| Bound MiB | 2.078× | 2.305× |
| BLOB control | 1.083× | 0.998× |
| API filter | 1.928× | 2.044× |

The tiny-string case won 5/12 demo pairs and 1/12 standalone pairs.
The short-string regression remains open. These checks do not change
the SQLite KEEP decision or the separate [cgrep vote](../blood/lab/apple/overlap/README.md).

### Standalone repeat after the matched scheduler comparison

A clean export of `70d648d` again [selected v16u2](results/apple/handoff/tuning.csv).
The [demo and sanitizer checks](results/apple/handoff/check.txt) matched
113,988 SQLite rows and 482,430 typed cells. All four versions and the
sanitized winner passed 219,322 bounded cases each. The carry, width
and fill mutations all failed verification. The nine [artifact hashes](results/apple/v16u2/artifacts.sha256)
matched before and after standalone timing.

The [demo](results/apple/handoff/demo.csv) overlapped repository tests.
After they finished, the [standalone run](results/apple/handoff/standalone.csv)
used the same two libraries with [87–90% idle](results/apple/handoff/host.txt)
before timing. Tiny strings won 8/12 pairs under concurrent load and
only **1/12** standalone. The regression persists and the SQLite
decision remains **KEEP**.

| SQL workload | Demo | Standalone |
| --- | ---: | ---: |
| 8 KiB chunks | 1.562× | 2.128× |
| Source lines | 1.077× | 1.117× |
| Multilingual | 2.728× | 3.360× |
| 0–15 byte strings | 1.039× | **0.972×** |
| Bound MiB | 2.039× | 2.293× |
| BLOB control | 0.954× | 0.992× |
| API filter | 1.861× | 2.047× |

### M4 repeat alongside the query release

The [new search](results/apple/queries/tuning.csv) picked `v16u8` in both rounds.
The [checks](results/apple/queries/check.txt) covered the four NEON variants,
the sanitized winner, three mutations, 113,988 SQLite rows and 482,430
typed cells. The [standalone run](results/apple/queries/sql.csv) and two
repeats used the same [artifacts](results/apple/queries/artifacts.sha256)
after the other tests finished. The [demo](results/apple/queries/demo.csv)
is recorded separately and excluded from the table.

| SQL workload | Median of 36 pairs | Stock vs stock, 12 pairs |
| --- | ---: | ---: |
| 8 KiB chunks | 2.109× | 0.987× |
| Source lines | 1.122× | 0.999× |
| Multilingual | 3.353× | 0.992× |
| 0–15 byte strings | **0.974×** | 1.003× |
| Bound MiB | 2.300× | 1.000× |
| BLOB control | 1.001× | 0.988× |
| API filter | 2.047× | 1.000× |

Tiny strings won 9/12 initially and 0/12 in each repeat. Their combined
median is a regression, so the SQLite decision remains **KEEP**.
Replay with `make -C examples/sqlite report HOST_CC=clang DATA=results/apple/queries`.

## Archived Linux results

The recorded run used a virtualized Intel Xeon Platinum 8370C, Linux x86-64, GCC 14.2.0, FTLC 0.4.28 and Lean 4.24.0. The final search narrowed 12 candidates to 6, then 3, then 2. It selected 64-byte AVX-512BW vectors and a GCC unroll hint of 4. Earlier exploratory searches picked a hint of 8. Treat these choices as local to the machine and load.

| SQL workload | Stock µs | Tuned µs | Paired speedup | Q1–Q3 | CPU ratio | Stock vs stock |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Filter 272 API documents | 454.39 | 83.14 | **5.19×** | 4.66–5.91 | 5.18× | 1.01× |
| One bound 1 MiB value | 774.87 | 146.31 | **5.20×** | 4.85–5.70 | 5.18× | 0.97× |
| Source in 8 KiB chunks | 8994.56 | 2385.72 | **3.93×** | 3.51–4.66 | 3.93× | 1.02× |
| 8,192 multilingual rows | 9517.97 | 2792.80 | **3.56×** | 3.03–4.07 | 3.56× | 0.99× |
| 276,609 source lines | 41835.85 | 35695.80 | **1.15×** | 1.07–1.25 | 1.16× | 1.00× |
| 131,072 strings of 0–15 bytes | 9756.20 | 10606.05 | **0.93×** | 0.87–1.01 | 0.93× | 1.00× |
| BLOB control | 85.30 | 84.90 | **1.01×** | 0.96–1.12 | 1.01× | 1.00× |

All 12 kernels passed 219,322 direct cases each. The complete libraries agreed on 113,988 rows and 482,430 typed cells. Both negative tests failed at the expected proof. The selected kernel also passed ASan and UBSan with leak detection disabled because LeakSanitizer could not run under the host tracer.

The API filter, the bound string, 8 KiB chunks and multilingual rows all improved in 36 of 36 comparisons. Tiny rows took about 8% longer in the median pair despite using SQLite’s scalar loop. The BLOB control was close to parity. Include the short-string case when deciding whether to use this patch.

These numbers describe warm, in-memory queries on one CPU. Workloads dominated by I/O, joins or other SQLite functions may see little effect. The patch is a host-specific experiment. It has no runtime ISA dispatch and has not been submitted to SQLite.

## Reproduce

Start at the repository root with the [normal build prerequisites](../../README.md#quick-start), x86-64 Linux, GCC, curl, unzip, diff and GNU patch. The CLean backend defaults to FTLC. GCC builds the SIMD code and both SQLite libraries with identical flags. For an offline run, put the pinned archive in `examples/sqlite/build/sqlite.zip`.

```sh
make
make -C examples/sqlite -j2 repeat
```

Use `demo` instead of `repeat` for one benchmark run. Run `make -C examples/sqlite report` to recompute the table directly from the checked-in samples without downloading SQLite or running Lean. The public project recipes expect staged inputs, so use the following targets from this directory.

| Command | What runs |
| --- | --- |
| `make verify` | Check the archive and amalgamation digests, generate all headers, snapshot the inputs and audit the candidate proofs |
| `make search` | Verify, test each supported kernel, time the survivors and generate a standalone patch |
| `make certify` | Search, replay the proof project with the actual winner and check the assembled function |
| `make demo` | Certify, build both SQLite libraries, compare SQL results and measure seven workloads |
| `make repeat` | Run the demo, two additional comparisons and an independent stock-versus-stock control |
| `make mutations` | Regenerate manifests and reject a bad carry, width 128 and a masked fill byte of zero |
| `make sanitize` | Run the selected kernel’s direct tests with AddressSanitizer and UndefinedBehaviorSanitizer |

Each invocation that searches can choose a different winner. To test one selection throughout, pass the targets together, for example `make -j3 repeat sanitize mutations`. Use `make clean` to remove the downloaded source, temporary proofs and local measurements. The SQLite source tree and compiled libraries stay in the ignored build directory.

The locally generated patch is `build/winner.diff`. [The measured patch](results/winner.diff) applies to the unmodified amalgamation with `patch -p1 < /path/to/winner.diff` from the directory containing `sqlite3.c`. It requires GCC and AVX-512BW. Regenerate on the deployment host to select among supported instruction sets. The build replays the patch without fuzz and compares the reconstructed source byte for byte.

## What changed

SQLite’s [length function](https://www.sqlite.org/lang_corefunc.html#length) stops counting text at the first NUL. The original scanner counts each high byte once, then consumes the whole following run of continuation bytes. A tempting shortcut of counting only non-continuation bytes loses an isolated leading continuation. For example, the bytes `80 80 41 00 42` give **2** in the pinned implementation.

[The mask calculation](src/tail.c) suppresses a continuation exactly when the preceding byte had its high bit set. The high bit of the last byte of one block becomes bit zero of the next block’s predecessor mask. The count increment is the number of live bytes minus the number of suppressed bits. A block containing NUL transfers to the scalar loop at its original address, preserving the incoming carry.

The first search improved long strings but slowed tiny rows. The second revision added an AVX-512 masked load to handle a partial final vector. Inactive lanes contain `0x01`, which contributes to none of the three masks. The final [SQL patch](src/replacement.c) keeps SQLite’s original scan for strings shorter than 16 bytes. The NULL, numeric and BLOB paths are unchanged. The vector loop uses constant local storage, with no allocation or copying of the input.

## What is proved

| Evidence | Scope |
| --- | --- |
| [Scalar contracts](proof/Tail.lean) | CLean parses the real C definitions of `cl_step` and `cl_skip`, checks their translation and compares compiler listings. Both helpers in the patch come from its generated C. |
| [Original loop](proof/Length.lean) | The two-pointer model agrees with a byte recurrence for every byte sequence, including malformed UTF-8 and embedded NULs. |
| [Vector masks](proof/Masks.lean) and [partial loads](proof/Partial.lean) | Bit packing, suppression, carry, NUL detection, count arithmetic, the exact live-lane mask and the neutrality of padding. |
| [Repeated scan](proof/Scan.lean) | The modeled result agrees with the original. Loads stay in the live span, accumulator updates fit and the signed return is exact for lengths below 2³¹. |
| [Native headers](proof/Native.lean) and [refinement](proof/NativeProof.lean) | Both full source files must match the checked grammar. NEON packing and the enabled lanes and contents of a fault-suppressing AVX-512BW load refine the scan, including the transition to scalar processing at NUL. |
| [Candidate profile](proof/Profile.lean) | The old and new SQL text share their surrounding code. Each header matches the width and hint grammar. Dispatch preserves the result for every admitted candidate. |
| [Delivery](proof/Delivery.lean) | The recorded winner belongs to the checked space. Expanding its includes and giving the generated helpers internal linkage reproduces the delivered replacement exactly. |

Inspect `build/release/Delivery.lean` for the assembled theorem and `build/release/Delivery.log` for the axiom audit. The [initial recipe](project.clean) and [delivery recipe](delivery.clean) use CLean’s existing public verification interface. The negative tests require both a failed theorem and an absent verification receipt.

The owner [length project](length.clean) precedes the patch recipe in both audits.
It pins the semantics and uses `oblige` to require exactly
`SQLite.Native.Contract candidateKernel candidateLanes`. It shares [lane packing](../../toolchain/simd/Simd.lean)
with cgrep. The [masked-load rule](../../toolchain/simd/Masked.lean)
requires in-bounds reads only on enabled lanes. The proof connects that
mask to the live prefix and shows that filling with 1 preserves the count.
The checked header accepts either signed or unsigned NEON sign tests.
Other changes outside the closed grammar are rejected, including changes
to inactive ISA branches.

**Trust boundary.** Review the canonical grammar's mapping to C control
flow, intrinsic semantics (including fault suppression, lane order and
full x86 classification by `Masks.block`), fixed-width ABI, preprocessing,
compiler, linker and SQLite API. The caller must supply an initialized
span shorter than 2³¹ bytes. The patch assumes successful UTF-8 conversion
gives a live, terminated span with an internal `n` excluding the terminator.
The upstream model has a trailing NUL. The kernel needs only the exact span.
The theorem concerns source semantics. There is no linked instruction
proof, optimality claim or proof of general SQLite behavior.

## Measurement protocol

1. [Generate and tune](tools/tune.c) 16-, 32- and 64-byte scans, each with an unroll hint of 1, 2, 4 or 8. Compile only widths supported by the host. Every eligible kernel must pass [bounded tests](tests/edges.c), including page-boundary and malformed inputs, before timing begins.
2. Rank by median thread CPU time over nine rotating trials per round on synthetic ASCII and mixed UTF-8 spans. Double the work per trial and retain the faster half each round. The training loop checks independent scalar checksums. It never reads the SQL benchmark data. See [all training samples](results/tuning.csv).
3. Build stock and patched amalgamations with `-O3 -march=native -fno-semantic-interposition -DSQLITE_THREADSAFE=1 -fPIC -shared -Wl,-Bsymbolic`. Compare types and values with [differential SQL tests](tests/check.c) on UTF-8, UTF-16LE and UTF-16BE databases, including generated columns, expression indexes and overflow pages.
4. [Benchmark](tools/bench.c) prepared statements on one pinned CPU. Alternate ABBA and BAAB order, with two half-samples per arm and 12 paired trials per workload per run. Calibrate query counts separately for about 100 ms per arm. Include stepping to completion, validating the returned integer and resetting. Exclude insertion, preparation and binding. Each query has an independent expected result.
5. [Report](tools/report.c) the median of 36 paired wall-time ratios from [run one](results/sql.csv), [run two](results/repeat1.csv) and [run three](results/repeat2.csv). The time columns are independent medians. The speedup is computed within each pair before aggregation. Q1 and Q3 summarize the middle half of the ratios. The [control](results/control.csv) uses 12 pairs with two independent copies of the stock library. Raw samples also include CPU time.

The table scans execute `SELECT sum(length(v)) FROM corpus`. Source rows contain the full SQLite amalgamation in chunks up to 8 KiB or split by line. Multilingual rows use nine language and emoji fragments. Tiny rows cycle through lengths 0–15. The BLOB control uses the same bytes as the 8 KiB case. The bound case runs `SELECT length(?1)` on an already-bound 1 MiB string. The filter runs `SELECT count(*) FROM corpus WHERE length(v) >= 512` on complete API comments from `sqlite3.h`. It returns 212 of 272 documents. The first six workloads informed the scalar and masked-tail revisions. The filter was added after the first search.
