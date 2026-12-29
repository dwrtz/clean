# Comparing verified C rewrites

The engineer owns the reference, input and storage limits, ISA semantics,
project recipe, target flags, tests, workload generator and decision policy.
Keep those files under separate review. A new proposal can change the C header
and its proof scripts. It cannot choose the proposition in the public
[`oblige` audit](Projects.md#owner-defined-obligations). The agent here is the
author of the proposed source. The runner needs no model, remote service or
runtime Lean support.

## Run on Apple Silicon

Use Python 3.9 or newer, Apple Clang, Make, sha256sum and Lean 4.24.0.
Start at the repository root.

```sh
export LEAN="$(elan which lean)"
make
make short-check
python3 toolchain/tests/test_optimize.py
python3 toolchain/optimize.py examples/blood/short/optimize.json --target apple-silicon --budget 120
python3 toolchain/optimize.py examples/sqlite/length/optimize.json --target apple-silicon --budget 210
```

The budget is in seconds for the experiment. Use `HOST_CC` and `CLEAN` for
compiler and verifier paths. Run in a trusted checkout. Both submitted C
and Lean elaborators can execute arbitrary code. Keep the toolchain,
preprocessor environment, owner files and evidence directory under the
reviewer's control. Hashes detect accidental changes. Anyone with write access to the
checker or the full record can subvert the experiment.

For another proposal, pass `--candidate path/to/implementation.h`. Repeat
the option to compare several proposals in one run. This replaces the
default proposal list. A directory may instead contain the target header
by its original name and any subset of the project's listed `proofs`.
Each candidate starts from the same snapshot. A separate owner change is
needed to support new syntax in the checked translation. On Linux use
`avx2` for cgrep or `avx512bw` for SQLite on CPUs with the requested
instructions and POPCNT. Supply a challenger explicitly for the latter.
These are compile targets without runtime feature dispatch.

## What gets measured

1. Read the project and capture inputs once. For each attempt, generate a
   fresh manifest, compile `test.c` from those bytes and run the independent
   differential test. Failed builds or comparisons remain in the log.
2. Screen all survivors on the same four seeded trials per workload. Run
   each sample in a fresh process. The timer covers repeated kernel calls
   through a volatile function pointer. Setup, warmup, scalar checks,
   proof and process launch are outside the timer. Each timed checksum
   must agree with the scalar oracle and the other implementations.
3. Verify the screen survivors with `clean verify`. Check the verifier's
   captured inputs against the compiler's snapshot. Keep the exact C,
   compiler flags, binary and proof logs even when a proof fails. Rank by
   the sum of per-workload median durations. On that same screen report
   **T_fastest_verified / T_fastest_test_passing − 1**. The fastest
   unsupported implementation can affect the gap but cannot win.
4. Freeze the incumbent and the fastest verified challenger by binary
   digest. Only then does the evaluator draw the independent confirmation
   seeds. Use the same generator on new data, 12 pairs per workload,
   rotating which executable goes first. A seed is never reused. Seeds
   and raw times are published after use. A rerun draws a new holdout.
5. Recommend PROMOTE only if every workload's median holds or improves,
   the ratio of summed medians is at least 1.02 and the challenger wins at
   least 70% of all pairs. Otherwise KEEP. Missing evidence, a failed
   incumbent, timeout or disagreement cannot authorize promotion. No
   command rewrites the shipped header. This is an advisory empirical gate,
   with no claim of statistical significance or formal proof of speed.

The first output line names a fresh directory under `build/optimize.*`.
Use `python3 toolchain/optimize.py --replay DIR` there to check the record,
frozen digests, input snapshots, test executables, logs and receipts and
recompute the decision. This verifies a historical experiment against its
captured files. A changed working tree needs a new run. The checked-in
reports contain raw timings and hashes, with paths shortened only in
`proofs.txt`. To rescore without local binaries or compiling anything, use

```sh
python3 toolchain/optimize.py --report examples/blood/short/results/apple/run.json
python3 toolchain/optimize.py --report examples/sqlite/results/apple/run.json
```

## Initial Apple M4 results

The [cgrep proposal](../examples/blood/short/movemask_neon.h) packs each
shifted comparison into an integer and intersects the words. The incumbent
intersects NEON lanes before packing. The [early-exit proposal](../examples/blood/short/skip_neon.h)
passed 113,460 cases, then failed the grammar check for its conditional
return. The [SQLite proposal](../examples/sqlite/length/signed.h) replaces
the unsigned high-byte comparison with a signed comparison to zero.
Both successful rewrites use unchanged specifications.

| Confirmation workload | Incumbent µs | Rewrite µs | Speedup |
| --- | ---: | ---: | ---: |
| cgrep dense | 568 | 506 | 1.123× |
| cgrep sparse | 739 | 993 | 0.744× |
| cgrep 129-byte tail | 3361 | 3482.5 | 0.965× |
| SQLite tiny | 487.5 | 483.5 | 1.008× |
| SQLite ASCII | 867.5 | 853.5 | 1.016× |
| SQLite mixed | 867 | 857 | 1.012× |
| SQLite malformed | 856 | 860.5 | 0.995× |

Each duration is the median time for a batch of calls. There was **zero
verification gap** on both screens. In each, the incumbent was fastest on
the sum of medians. Both decisions were **KEEP**.

- [cgrep timings](../examples/blood/short/results/apple/run.json) gave 0.937×
  and 12/36 wins. [Verifier times](../examples/blood/short/results/apple/proofs.txt)
  were 12.02 s for the incumbent, 8.09 s for the rewrite and 6.21 s for the
  unsupported candidate.
- [SQLite timings](../examples/sqlite/results/apple/run.json) gave 1.008×
  and 22/48 wins. [Proofs](../examples/sqlite/results/apple/proofs.txt)
  took 15.78 s and 15.53 s. There were 99,466 differential cases per build.

These were the initial driver runs, with no CPU pinning. Earlier development
runs also returned KEEP. The baselines here are the extracted production
kernels. See the [separate process comparison](../examples/blood/lab/apple/README.md)
for the main revision and source-built Blood, and the [full SQL test](../examples/sqlite/README.md#apple-silicon)
for the comparison against upstream SQLite.

## Five-byte NEON schedules

The [five-byte cgrep experiment](../examples/blood/five/README.md) uses
the same optimizer with four C implementations. The [probe library](simd/Probes.lean)
proves a conjunction of shifted byte comparisons exact for any covered
width. A tested prefix that rejects a lane permits skipping the remaining
comparisons on that lane. The block skip additionally requires every lane
to fail and no incoming match. The owner pins the grammar, reference,
domain and shared helpers. The agent can reorder probes and choose the
skip point without a new grammar or a change to the theorem.

The first-two-byte filter lost the dense workload. The unfiltered
kernel then entered a [second comparison](../examples/blood/five/confirm.py)
against the production CLI. It improved aggregate time but regressed
on sparse logs. Neither proposal shipped. The two sets of raw samples,
proof logs and replay commands are in the [experiment report](../examples/blood/five/README.md).

The [adaptive experiment](../examples/blood/adaptive/README.md) freezes
all four verified loops and lets the agent write the selector. Each C
proposal can change the sample length, second probe, ordered threshold
rules, short-input path and fallback. [The proof](../examples/blood/AdaptiveProof.lean)
checks sampling bounds separately from the theorem that any choice
gives the reference answer. Even unreachable callees must verify.
The optimizer compares the chosen selector with the direct kernel.
A separate [CLI runner](../examples/blood/adaptive/process.py) compares
the same finalist with production. Either stage can veto shipping.

The [promoted revision](../examples/blood/compact/README.md) keeps both
votes and the previous input domain. It adds one 64-bit NEON reduction
and a scalar loop over legal starts. On the M4 the new implementation
won 94/96 kernel pairs and 34/36 process pairs. The [source proof](../examples/blood/CompactProof.lean)
shows why any remaining LF bytes have no effect on the result.
Use `make compact-check` for the new proof and mutation suite.

## Protecting other literal widths

The [single-lane short-count experiment](../examples/blood/layout/README.md)
reuses the compact mask with the original one-to-four-byte contract.
Its kernel won 112/120 pairs, but the process vote kept the incumbent.
The [process check](../examples/blood/layout/guard.py) requires both a
gain on the proposed path and evidence of stable performance on the
other scanner. A short-count trial protects three five-byte workloads.
A new five-byte confirmation protects all four shorter widths. The
two original Blood suites are reported separately and have no vote.

## Fused NEON scan

**PROMOTE.** The [new cgrep kernel](../examples/blood/short_neon.h) won
36 of 36 fresh Apple M4 pairs. The ratio of summed medians was **1.611×**.
These are elapsed times per kernel batch. Process startup, mapping, parsing
and output are outside this measurement.

| Held-out workload | Previous µs | Packed µs | Speedup |
| --- | ---: | ---: | ---: |
| Dense, one byte | 561.5 | 310.5 | 1.808× |
| Sparse, three bytes | 730.5 | 444.5 | 1.643× |
| 129-byte suffix workload, four bytes | 3218.5 | 2045.0 | 1.574× |

The starting hypothesis was to skip LF and popcount work on empty
blocks. The [proposed loop](../examples/blood/short/sparse_neon.h) also
uses a four-vector load, shares the unshifted load with the LF test,
packs bits with pairwise adds and calls the loop with a constant width.
[Controls](../examples/blood/short/variants.py) separate the branch and
dispatch choices. All five builds passed 113,460 independent cases each
and the same proof obligations. The fastest tested implementation also
verified, giving a **0% verification gap** on the screen.

| Screen implementation | Dense µs | Sparse µs | Tail µs | Proof s |
| --- | ---: | ---: | ---: | ---: |
| Previous, two 32-byte pieces | 566.5 | 735 | 3287 | 9.21 |
| c1 packed, no skip | 317 | 453 | 2050.5 | 8.76 |
| c2 skip if empty with no carry | 420 | 443 | 2045 | 8.72 |
| c3 same skip for widths 2–4 only | 318.5 | 453 | 2067.5 | 8.80 |
| c4 skip with a runtime width | 343 | 586.5 | 3242 | 8.71 |

The skip helped slightly on sparse data and cost more on the dense
screen. Only c1 advanced. The [freeze record](../examples/blood/short/results/fused/freeze.json)
identifies the two timed test binaries. The [run](../examples/blood/short/results/fused/run.json)
includes seeds, raw paired observations, compiler options, target,
proof durations and hashes. The [five verification runs](../examples/blood/short/results/fused/proofs.txt)
took 44.19 seconds in total.
The promoted header matches c1 byte for byte. The CLI compiles it in
its own translation unit. Its binary has a separate hash. On this build
`otool -L` reported only libSystem and `otool -tvV` showed NEON
`addp.16b` and `addp.8b`. This inspection does not certify the linked code.

The [input policy and reference](../examples/blood/ShortSpec.lean),
scalar C, differential oracle, workload generator and decision thresholds
are unchanged. The owner added the new syntax and its semantics to the
pinned checker before the comparison. The checker accepts OR trees over
comparison vectors, a conditional skip with proof of coverage and carry
safety, and an optional width dispatch. Other C control flow remains
outside the grammar. See the [trust boundary](../examples/blood/README.md#checked-short-literals).

Rescore the saved run from the repository root with

```sh
python3 toolchain/optimize.py --report examples/blood/short/results/fused/run.json
python3 toolchain/check_promotion.py examples/blood/short/optimize.json examples/blood/short/results/fused
```

The second command also reconstructs the winning manifest and recipe
from the current checkout. It checks the source and proof inputs, policy,
driver, recorded flags and frozen binary identifiers. It fails on a stale
source edit even if the project's own manifest has been refreshed.
Use `make short-check` to rerun Lean. Use `--replay` on the local
experiment directory for the original artifacts and full verifier logs.
The [command measurements](../examples/blood/lab/apple/fused/README.md)
compare the promoted binary with the previous version, main and Blood.

On the measurement host this also reproduced the c1 **test binary**
byte for byte. Keep the relative output name `../test`. Changing it
to `test` produced different Mach-O metadata here. Binary identity
across SDKs or compilers is not assumed.

```sh
d=$(mktemp -d)
mkdir "$d/input"
cp examples/blood/short_neon.h examples/blood/short_scalar.h examples/blood/short.h \
   examples/blood/short/test.c toolchain/simd/bench.h "$d/input/"
(cd "$d/input" && /usr/bin/cc -std=c17 -O3 -Wall -Wextra -Werror -fno-lto \
    -mcpu=native test.c -o ../test)
sha256sum "$d/test"
"$d/test"
```

To regenerate the four proposals and run a **new** holdout, export the
commit with the extended checker and the previous incumbent. This leaves
the current checkout untouched. The default project command on the tip
uses the promoted incumbent and the original proposal list.

```sh
set -eu
export LEAN="$(elan which lean)"
scratch=$(mktemp -d)
git archive 572852f46ea1fe916c8c49ca54798f1a069d6221 | tar -x -C "$scratch"
cd "$scratch"
make
python3 examples/blood/short/variants.py build/proposals
python3 toolchain/optimize.py examples/blood/short/optimize.json \
  --target apple-silicon --budget 180 \
  --candidate build/proposals/packed.h --candidate build/proposals/sparse.h \
  --candidate build/proposals/hybrid.h --candidate build/proposals/dynamic.h
```
