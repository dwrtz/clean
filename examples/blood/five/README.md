# Five-byte literals on Apple Silicon

The existing short counter stops at four. This experiment adds a separate
[domain](../FiveSpec.lean) for exactly five nonzero ASCII bytes excluding
LF. It uses the original LF and EOF reference on an immutable text span
of fewer than 2⁶³ bytes, with no padding. It shares the scalar tail and
the little-endian AArch64 mask helper. See the [ABI and trust assumptions](../README.md#checked-short-literals).

## Decisions fixed before evaluation

1. The kernel control is the unfiltered 64-start NEON loop. Compare
   [endpoints](endpoints.h), [first byte](first.h) and [first two bytes](pair.h).
   They differ in the order of comparisons and the point where a zero
   result can skip the remaining work. Use the [project policy](optimize.json)
   and the standard optimizer. Test sparse hits, dense hits, endpoint
   collisions and partial blocks. A full KEEP retains the unfiltered
   control for the next comparison. An incomplete experiment blocks the
   next comparison. Each advanced header must have a successful proof.
2. The production incumbent at `d42712b` uses the general candidate
   visitor for five bytes. This path is outside the earlier short proof.
   Freeze the two CLI binaries before generating fresh files. Compare
   strict, single-worker `-c ERROR` with drained pipes and fresh processes.
   Generate 12 pairs each on sparse logs, frequent hits and endpoint
   collisions. Alternate which command goes first. Every output must
   agree with rg. Require at least 70% wins, a ratio of summed medians
   of at least 1.02 and no individual median regression. Keep the current
   CLI on failure or incomplete evidence. Only the five-byte count
   dispatch is eligible for this change.
3. The original, fixed Blood files are diagnostics. They were used for
   exploratory measurements. Neither they nor their timings enter either
   confirmation. Report the 20-process and 12-task suites separately.

## Source guarantee

[FiveSpec](../FiveSpec.lean) reuses the same byte-level reference as the
[one-to-four-byte counter](../ShortSpec.lean). The new domain is
inhabited and leaves the earlier width restriction in place.
[FiveSource](../FiveSource.lean) defines the relation between the two
shared C headers, the exact five-byte header and the reference. The
[public recipe](../five.clean) retains the original obligations and
requires the kernel to check `CLean.Five.verified` against
`CLean.Five.Contract shortScalar shortNeon fiveCode`.

The [parser](../FiveAgent.lean) proposes a schedule. Lean must reproduce
all three headers exactly, including the original `short_mask` and
`short_tail`. The [probe rules](../../../toolchain/simd/Probes.lean)
allow any finite list of shifted equality tests after the initial
unshifted comparison. Repeats and reordering are allowed. Each text
displacement and key index is read separately. They must agree, lie
inside the pattern and cover all five positions. One optional zero
test can follow any prefix. Its OR tree must cover every vector and
the skip must require an empty incoming carry. An unsuccessful prefix
cannot become a hit by ANDing more comparisons.

[FiveProof](../FiveProof.lean) proves the scalar and NEON runs terminate
with the reference count. For 64 starts, the last legal shifted load
reads through byte 67, so the vector loop requires 68 readable bytes.
The proof bounds count and position arithmetic, reuses the checked mask
packing and modular subtraction, and handles every remaining byte and
the final pending line. Unsupported loop shapes or alternate spelling
fail the byte-for-byte check. This is a restricted C grammar. It trusts
its source interpretation, intrinsics, compiler and ABI. It does not
verify the CLI's parser, dispatch, caller storage or linked instructions.
The timed CLI linked only libSystem. Lean runs during verification.

## Exploration

In the [initial ten pairs](results/apple/exploration.json) the previous
CLI took 9.97 ms on `edge.log` and 10.32 ms on `log50m.txt`.
Source-built Blood took 7.48 and 8.03 ms respectively. A separate
seven-round exploration tried the shared scanner at width five
(`full`), two endpoint schedules (`end`, `end2`), the first byte
(`start`), first pair (`first2`) and a skip after all probes (`all`).
The first byte alone gave the lowest median on both fixed logs.
The first pair did better on the synthetic near misses. These prototypes
were tested against rg before the formal experiment. No proof or
promotion is claimed for the exploratory builds.

The raw record retains nanoseconds, header sources or references,
digests and the shuffled order reconstructed with Python 3.12's
`Random(77)` after one warmup per file. The baseline alternated
production and Blood after two warmups. The additional files repeat
`ERROR ERROR ERROR\n`, `EARLR.......\n` or `DEBUG no match......\n`
as many times as fit in 16,000,000 bytes, then append `ERROR`.
Only the three proposals in the frozen project competed with the
unfiltered control in the new kernel workload.

## Kernel confirmation

**KEEP the unfiltered control.** The frozen first-two-byte filter
won 33/48 pairs and had a 1.287× ratio of summed medians. Its dense
time increased 22.6%. The filter that compares endpoints first was
particularly expensive when the two endpoints matched frequently.

| Screen, µs per batch | Sparse | Dense | Endpoint collisions | Tail | Proof s |
| --- | ---: | ---: | ---: | ---: | ---: |
| Unfiltered | 587.5 | 582 | 583 | 680 | 12.46 |
| c1 first and last | 198.5 | 711 | 839.5 | 572.5 | 12.10 |
| c2 first | 129 | 650 | 793.5 | 579 | 12.19 |
| c3 first two | 199.5 | 713.5 | 340 | 592 | 12.16 |

| Holdout, µs per batch | Unfiltered | First two | Speedup |
| --- | ---: | ---: | ---: |
| Sparse | 583 | 196.5 | 2.967× |
| Dense | 582 | 713.5 | 0.816× |
| Endpoint collisions | 588 | 341 | 1.724× |
| Tail | 728 | 676.5 | 1.076× |

Apple M4, macOS 26.5.2, Apple Clang 21.0.0, Lean 4.24.0.
The [timer](../../../toolchain/simd/bench.h) runs repeated calls,
excluding input generation and process startup. All four variants
verified and passed the independent tests. On the same screen the
verification gap `T_fastest_verified / T_fastest_test_passing - 1`
was **0%**. Verification took 48.91 s of the 53.36 s experiment.
See the [raw run](results/apple/run.json), [binary freeze](results/apple/freeze.json)
and [logs with paths shortened](results/apple/proofs.txt).

## Whole-command confirmation

**KEEP the previous CLI.** The [trial dispatch](dispatch.patch) against
`d42712b` won 29/36 pairs with a 1.231× aggregate improvement. Sparse
files took 5.9% longer by median. The per-workload rule vetoed the change.
Production at that time kept the general visitor for five bytes. The [compact revision](../compact/README.md) later passed both gates. The separate
trial runs `count_five` in the real cgrep CLI for single literal counts.

| Fresh files, ms | Production | Trial | Speedup | Trial wins |
| --- | ---: | ---: | ---: | ---: |
| Sparse | 6.736 | 7.136 | 0.944× | 6/12 |
| Frequent | 9.799 | 5.731 | 1.710× | 12/12 |
| Endpoint collisions | 6.953 | 6.206 | 1.120× | 11/12 |

[Confirmation](confirm.py) compiled plan 3 with Clang at `-O3` from the
verified snapshot, checked equality with the built CLI, then
[froze the binaries](results/apple/cli-freeze.json). Initial host samples
were 89.86% and 92.9% idle. Each pair used a new file with 262,144
variable-length rows and a final hit with or without LF. Sparse and
collision workloads use an expected hit rate of 1/32. The latter
substitutes `EQQQR` for `INFO`. Frequent hits use 1/2. Generation and
the independent rg count were outside the timer. Files can be warm.
The [36 pairs](results/apple/cli.json) retain the long
first-launch times of 396 and 176 ms on the first frequent pair.
Candidate search ended before generating these files. The
[Blood results](../lab/apple/five/README.md) use other inputs.

## Reproduce on Apple Silicon

From the root with the [Apple prerequisites](../../../README.md#apple-silicon),
Python 3.9+, patch and jq, run

```sh
export LEAN="$(elan which lean)"
make
make five-check
make -C examples/blood five-candidate
make -C examples/blood replay-apple
```

The first test rebuilds manifests for four proven headers and eight
rejections. It checks the precise diagnostic and absence of receipts
for the 67-byte guard, wrong key, missing comparison, one-byte overread,
ignored pending line, dropped lanes, lost borrow and unsupported tail.
Each positive runs 162,317 differential cases with and without ASan/UBSan.
The trial build prints its private executable path under
`examples/blood/build/`. It leaves the installed cgrep untouched.
Replay checks the saved records, reconstructs the dispatch and the
holdout inputs, and rescores without timing again.

For a new experiment use a checkout containing `d42712b` in Git history.
Run on a quiet machine. Keep the same verifier build between steps.

```sh
set -eu
export LEAN="$(elan which lean)"
make
log=$(mktemp)
python3 toolchain/optimize.py examples/blood/five/optimize.json \
    --target apple-silicon --budget 240 >"$log"
run=$(head -1 "$log")
python3 toolchain/optimize.py --replay "$run"
make -C examples/blood FIVE_RUN="$run" five-candidate >"$log"
cli=$(sed -n 's/^Trial CLI in //p' "$log")
test -x "$cli"
python3 "${cli%/build/cgrep}/five/confirm.py" --kernel "$run"
```

The stage copies the selected header and permitted proofs into the
trial only. It checks the frozen inputs again and rebuilds with the
public verifier. The final command writes a new directory with the
executables, hashes, seeds, output counts, timing order and raw times.
A KEEP leaves production untouched. Promotion still requires review.
