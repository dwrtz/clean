# Compact five-byte NEON counts

## Experiment fixed before timing

The Apple M4 branch starts at `465af63`. Its production cgrep source
and executable are identical to those in the [earlier adaptive
experiment](../adaptive/README.md) at `7f595fd`. The unfiltered
[five-byte loop](../five_neon.h) remains the separate kernel control.
The [reference](../ShortSpec.lean), [permitted inputs](../FiveSpec.lean),
[workload generator](../adaptive/test.c), [timer](../../../toolchain/simd/bench.h)
and [process protocol](../adaptive/process.py) are unchanged.

The earlier challenger lost 2.05% on 132–163 byte inputs. The new C
routes inputs shorter than 513 bytes directly to the dense loop.
It keeps the 512-start sampler, original thresholds and filtered
callees on longer inputs. The dense loop now packs eight groups of
eight flags into a single 64-bit lane and ends its scalar suffix
at the last legal match start. The four [proposals](optimize.json)
vary shifted probe order and whether the scalar loop checks the first
byte before reading the rest. The first key byte always uses the
unshifted vector in the block loop.

* Screen the control and four proposals on the same six workloads
  with five rounds each. Select the verified proposal with the lowest
  sum of workload medians. Freeze the executable before generating
  sixteen fresh pairs per workload.
* Compare that one verified CLI with the previous production CLI on
  twelve fresh alternating pairs each of sparse, frequent and
  endpoint-collision files. Use `--strict-fast -j1 -c ERROR`, drained
  pipes, independent rg parity and a new process for every launch.
* Each stage requires ≥1.02× by ratio of sums of medians, at least
  70% paired wins and no single median regression. Both stages must
  approve. Keep production after either veto, a proof failure of
  the finalist or incomplete evidence. Neither confirmation may be
  used for candidate selection. The Blood suites have no vote.

## What is proved

[CompactSource](../CompactSource.lean) adds a closed grammar to the
[public verifier recipe](../compact.clean). It reuses the existing
probe semantics, line-count proof and adaptive selection relation.
The [proof](../CompactProof.lean) equates the three levels of NEON
pairwise addition to the ordered 64-bit pack. It then reduces the
new block transition to the verified five-byte transition. All
shifted reads, counters and termination are checked. The one
intentional wrapping operation is unsigned subtraction with borrow.

The final four bytes may include LF. With no legal start left, an
incoming hit contributes exactly once, either at the first LF or
at EOF. This holds for empty inputs, fewer than five bytes, a final
hit crossing a vector boundary and any pattern of trailing LFs.
Both scalar comparison strategies implement the same byte predicate.

The exact scoped macro binds the dense dispatches to `five_compact`.
The proof still checks all four original headers, including unreachable
callees. As in the [earlier experiment](../adaptive/README.md), this is
a source proof. The restricted C and intrinsic semantics, little-endian
AArch64 ABI, preprocessor and include environment, compiler, linker,
input storage and CLI choice of the permitted domain remain trusted.
Linked instructions are outside the theorem. Lean runs at build time.

## M4 kernel results

Apple M4, macOS 26.5.2 arm64, Apple Clang 21.0.0, Lean 4.24.0.
Before screening the last two CPU samples were 91.93% and 90.53%
idle. No affinity was imposed. The unchanged driver compiled at
`-O3 -fno-lto -mcpu=native` and timed repeated calls per batch.
The [development pilot](results/apple/pilot.jsonl) used eleven
shuffled rounds per task. Its first row identifies the source
digests. The version skipping comparisons on pending lines had
large outliers on short inputs and was excluded before screening.
The [replay tests](test_review.py) reconstruct all six pilot headers
and check their digests. The pilot used the same benchmark C and
compiler flags. These prototypes were differential-tested only.
No pilot timings enter either confirmation.

| [Screen](results/apple/run.json) | Probe order | Scalar precheck | Sum of medians, µs | Proof s |
| --- | --- | --- | ---: | ---: |
| [Control](../adaptive/adaptive.h) | 0–4 | Original tail | 3897 | 17.86 |
| [c1](first.h) | 0–4 | Yes | 2537 | 19.40 |
| [c2](all.h) | 0–4 | No | 2567 | 19.47 |
| [c3](first_reverse.h) | 0, 4, 3, 2, 1 | Yes | 2531 | 19.59 |
| [c4](all_reverse.h) | 0, 4, 3, 2, 1 | No | 2581 | 19.51 |

All five passed the differential tests and verified. The screen gap
`T_fastest_verified / T_fastest_test_passing - 1` was **0%**.
[Verification](results/apple/proofs.txt) consumed 95.83 s of 103.35 s.
The narrow lead over c1 determined selection under the rule. It
does not establish that reverse order alone is faster.

| Held-out batch | Control µs | [Frozen c3](results/apple/freeze.json) µs | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Sparse | 586.5 | 129 | 4.547× | 16/16 |
| Dense | 583.5 | 508.5 | 1.147× | 16/16 |
| Endpoint collisions | 586.5 | 354.5 | 1.654× | 15/16 |
| Tail, 132–163 bytes | 809.5 | 588.5 | 1.376× | 16/16 |
| Sparse then dense | 588.5 | 389 | 1.513× | 16/16 |
| Moderately frequent | 586 | 523 | 1.120× | 15/16 |

The kernel vote was **PROMOTE** at 1.501× and 94/96 paired wins.
The tail comparison uses the concurrently timed control, with new
inputs. The earlier 2.05% loss remains in its original report.

## Whole-command confirmation and promotion

**PROMOTE c3.** The CLI won 34/36 pairs at **1.417×**, with all
three medians improved. The [binary freeze](results/apple/cli-freeze.json)
records the plan-3 Clang builds, ledgers, scripts, rg and verifier
receipts. The [raw pairs](results/apple/cli.json) include ordering,
output parity, input digests, seeds and process times. Before rebuilding
the control for this comparison the host measured 91.11% and 91.55%
idle. This is a single M4 result. The file cache may be warm.

| Fresh logs | Production before, ms | Winner, ms | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Sparse | 6.587 | 4.480 | 1.470× | 12/12 |
| Frequent | 10.136 | 7.425 | 1.365× | 12/12 |
| Endpoint collisions | 7.201 | 4.981 | 1.446× | 10/12 |

The normal Apple build captures [first_reverse.h](first_reverse.h) as
`adaptive.h` and verifies [compact.clean](../compact.clean) before
compiling the CLI from that snapshot. The dispatch applies only to
count-only, single five-byte literals on AArch64. The one-to-four
byte path is unchanged. The [Blood comparison](../lab/apple/compact/README.md)
scores the original tasks separately from this decision.

## Reproduce

From a fresh checkout on Apple Silicon with the [Apple prerequisites](../../../README.md#apple-silicon),
Python 3.9+ and patch, run these commands at the repository root.

```sh
export LEAN="$(elan which lean)"
make
make compact-check
make -C examples/blood HOST_CC=clang check sanitize
make -C examples/blood replay-compact
```

The proof suite regenerates manifests for seven rejections and five
positive builds. It checks the precise diagnostics and absence of any
success receipt. Each positive runs 53,326 cases against the independent
line oracle with and without sanitizers. The four challengers also run
128 one-hot and one-clear masks and 28,422 boundary cases each.
`(cd examples/blood && sh short/stale.sh)` edits both installed counters
in a private checkout with preserved timestamps.

Replay checks the archive, reconstructs all five optimizer snapshots,
regenerates the file hashes and counts, checks seed independence, and
rescores both votes and the Blood data. It does not retime the workloads.
On the recorded Apple toolchain, `make -C examples/blood HOST_CC=clang reproduce-compact`
also checks the verified source ledger, receipt and executable against
the measured winner. Other toolchains can produce different binaries.

### Run another comparison

The [review helper](review.py) stages the original control in a temporary
directory, reverses the exact dispatch patch and checks the resulting
source hash. This lets the same immutable selector and CLI measurement
scripts replay both experiments after promotion. For new measurements
use a checkout containing `7f595fd` in history and a quiet Apple host.
Keep the same CLean build through confirmation.

```sh
set -eu
export LEAN="$(elan which lean)" HOST_CC=clang
make
log=$(mktemp)
python3 toolchain/optimize.py examples/blood/compact/optimize.json \
    --target apple-silicon --budget 300 >"$log"
run=$(head -1 "$log")
python3 toolchain/optimize.py --replay "$run"
make -C examples/blood COMPACT_RUN="$run" compact-candidate >"$log"
cli=$(sed -n 's/^Trial CLI in //p' "$log")
test -x "$cli"
python3 examples/blood/compact/review.py confirm --kernel "$run" --cli "$cli"
```

The local run retains binaries, raw logs and all captured inputs. The
checked-in archive retains hashes, test and proof logs with local paths
shortened, and all observations. Further experiments leave the installed
sources in place.

New `confirm` runs use the [cross-workload check](../layout/README.md)
with the three five-byte tasks as the primary comparison and all four
short widths protected. They still use the pre-dispatch control.
To rescore one of these runs, supply its printed vote directory as
`VOTE` and keep the optimizer directory intact.

```sh
python3 examples/blood/compact/review.py replay --kernel "$run" --evidence "$VOTE"
```

The original archive replays its original three-task vote with
`make -C examples/blood replay-compact`.
