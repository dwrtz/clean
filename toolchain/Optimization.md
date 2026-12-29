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

## Apple M4 results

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

These are the final driver runs, with no CPU pinning. Earlier development
runs also returned KEEP. The baselines here are the extracted production
kernels. See the [separate process comparison](../examples/blood/lab/apple/README.md)
for the main revision and source-built Blood, and the [full SQL test](../examples/sqlite/README.md#apple-silicon)
for the comparison against upstream SQLite.
