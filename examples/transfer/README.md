# Did the optimizer transfer?

**Yes for this class of byte scans.** All three verified alternatives met
the frozen promotion thresholds on an Apple M4. Every workload exceeded
2× its starting C. See the [nine workload rows, screening comparisons,
and costs of failed and successful proofs](RESULTS.md).

| New project | What the agent did | Held-out result |
|---|---|---:|
| [C-locale words and lines](words/Goal.lean) | Shared a separator predicate, carried it across vector boundaries and counted starts | 7.594× |
| [Video luma statistics](luma/Goal.lean) | Shared one load across minima, maxima, sum and out-of-range count | 7.982× |
| [Sample changes at three lags](lags/Goal.lean) | Fused three passes, sharing the current sample across six reductions | 8.806× |

Each result compares a single selected binary with its original scalar
implementation on 36 fresh pairs. The two ports were single-pass already.
Separate hand-written C controls ran in screening only. The selected C
was 4.313×, 4.592× and 8.488× faster than those controls in screening.
All three controls passed native tests. Each lacked a matching proof
witness and was ineligible for promotion. The verification gap was 0%
in all three tested pools. A wider search could change that.

The measurements exclude application startup and I/O. They make no claim
about speeding up macOS wc, FFmpeg or the whole-command Blood challenge.
These are promotion decisions for the three example kernels. The selected
standalone headers are [words](evidence/words/shared/kernel.h),
[luma](evidence/luma/shared/kernel.h) and [lags](evidence/lags/synthesized/kernel.h).
The original files remain available for replay.

## What the evidence supports

In the word-count run the sampled circuit incorrectly treated a tab as
a nonseparator. [Lean rejected the guess at byte 9](evidence/words/probe/proof.log).
The agent restarted with the witness and all 256 values, then
[proved](evidence/words/synthesized/Proposal.lean) that a wrapping byte
subtraction of 9 followed by comparison with 4 recognizes bytes 9 to 13.

For video, the [first circuit](evidence/luma/probe/Proposal.lean) compared
the wrapped difference from 16 to 235. [Lean returned 236](evidence/luma/probe/proof.log).
The [replacement](evidence/luma/synthesized/Proposal.lean) compares the
difference to 219. Both campaigns kept the original contract.

**The arithmetic rewrites had no measurable independent benefit.**
For each port Apple Clang produced a byte-identical test executable from
the rewritten and plain shared NEON graphs. The recorded SHA-256 digests
start with `5ba77ab9` for [words](evidence/words/run.json) and
`fc5ebe4e` for [luma](evidence/luma/run.json). The slight ordering
difference between these two names in screening is noise. Both labels
were timed as planned. Only one entered confirmation against a different
scalar binary. The speedups demonstrate vectorization and scheduling.
The feedback experiment demonstrates correction of invalid expressions.

The [additional draw](DRAW.md) yielded offsets 3, 61 and 48. The agent
combined operations on all three sample pairs into a single pass.
The single-pass header and the separate-reduction alternative have
distinct digests in the [evidence](evidence/lags/run.json).

## Independence and scope

1. Commits `a6f05d0` and `2ee8bff` implement and freeze the proof library,
   agent, evaluator and promotion rules. The development fixture used
   neither application. The [machine lock](../../toolchain/scan/frozen.sha256)
   covers the source of the general machinery, including the shared
   scoring module. The public CLean verifier was unchanged.
2. Commit `66424db` fixes the [two ports, controls, and test plan](PLAN.md)
   before timing. The installed macOS wc agreed on 56 inputs in the C
   locale. FFmpeg 8.1 agreed on 288 neutral-chroma 16×16 frames, including
   every constant luma byte. Both checks cover the original C, independent
   scalar oracle, control and chosen NEON implementation.
3. After those campaigns, `4b84c6c` fixed an additional random program
   generator and `1723b80` fixed its one draw before search. This additional
   test is synthetic. There was no change to the optimizer or selection
   rule between runs.
4. Each job used different screening and confirmation generators and
   54 distinct byte streams. The feedback inputs were Lean counterexamples.
   The optimizer saw only the scalar graph and feedback. This is a local
   evaluation with independently checked behavior. The same contributor
   wrote the optimizer and the ports. No outside party administered a
   blind trial. The scalar ports use the accepted C grammar. The proof
   does not establish equivalence to the original external applications.

The [language, proof boundary and evaluator assumptions](../../toolchain/Scans.md)
apply here. The selection records are preserved as Git artifacts. Proofs
are at source level. Inspecting equal hashes is an empirical check of a
particular build.

## Replay from a clean checkout

Use native Apple Silicon, Python 3.10 or newer, Apple Clang and the pinned
Lean toolchain. From the repository root run

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make scan-check scan-replay
make scan-external
```

The last command additionally needs FFmpeg with the signalstats and
metadata filters and macOS `/usr/bin/wc`. The replay reconstructs the
search, regenerates each candidate and all workload bytes, repeats the
positive and negative proofs and native checks, then checks the recorded
decisions and report. It uses the original paired timings. For a quick
rescore without invoking Lean use

```sh
python3 -B examples/transfer/report.py --check
git diff --exit-code 2ee8bff -- toolchain/scan toolchain/optimize.py
```

For entirely new measurements, use a quiet machine. Set the project to
`words`, `luma` or `lags` and run once per project. Each invocation prints
its new job directory under `build/`.

```sh
project=examples/transfer/words
python3 -B toolchain/scan/agent.py "$project" --frozen --target apple-silicon \
    --budget 240 --candidate "$project/control.h"
```
