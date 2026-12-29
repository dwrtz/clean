# Adaptive five-byte counts on Apple Silicon

## Rules fixed before confirmation

The engineer's [five-byte domain](../FiveSpec.lean), byte reference,
line semantics and storage assumptions are unchanged. The starting Apple
build is `7f595fd`. It calls the general candidate visitor for five bytes.
The previous [unfiltered scan](../five_neon.h) is a separately verified
kernel control. This is the original KEEP experiment. The [subsequent compact scanner](../compact/README.md) shipped after both votes passed.

* Use the [project policy](optimize.json) and the same optimizer on
  Apple Silicon. Screen four C selectors and the direct control on
  sparse, dense, endpoint-collision and tail workloads, a sparse-to-dense
  transition and moderately frequent hits. Use five rounds, rank the
  verified proposals by the sum of medians and freeze one challenger.
* Confirm against the unfiltered loop with 16 new pairs per workload.
  Require a ratio of summed medians of at least 1.02, at least 70% wins
  and no workload median regression. Report the gap between the fastest
  verified and fastest test-passing implementation on the screen.
* Compare the same challenger in the actual CLI against production, even
  if the kernel vote vetoes shipping. Use fresh files from the prior
  [process generator](../five/confirm.py), with 12 alternating pairs
  each of sparse, frequent and endpoint-collision logs. Run fresh
  processes with `--strict-fast -j1 -c ERROR`, drained pipes and exact
  rg parity. Apply the same three thresholds. Both votes must pass.
  A failed proof, incomplete evidence or either KEEP retains production.
  Do not search or retune on either confirmation.
* Keep original Blood tasks outside both votes. No Linux AVX timings
  contribute to the native arm64 measurements.

## What Lean checks

[AdaptiveSource](../AdaptiveSource.lean) defines the C grammar and
execution relation. [The public recipe](../adaptive.clean) captures the
scalar and NEON helpers, the four loop headers, [their names](router.h)
and the actual selector. It retains the existing one-to-four and
five-byte obligations. The new obligation applies the pinned contract
to all eight source strings. The [proposer](../AdaptiveAgent.lean) parses
an optional sample, short-input fallback and an ordered list of
threshold tests. It must reproduce every byte. A direct call with no
sample is also legal.

Each sample step reads two groups of four 16-byte vectors at an
unshifted and a shifted address. It compares the first key byte and
an additional key byte, counts set bits in the single and intersected
masks, and advances 64 starts. [AdaptiveProof](../AdaptiveProof.lean)
bounds every lane and both key accesses. It checks that the last
shifted load fits, that integer literals fit the C types and that
neither sum nor the loop counter can wrap. The sample terminates
after a whole number of blocks. A misaligned key index is rejected
even though a poor estimate cannot change the final answer.

The `anyChoice` theorem gives the original reference count for **any**
callee. All four headers have to satisfy [Five.Contract](../FiveSource.lean),
even unreachable ones. The chosen scanner starts at zero with an empty
carry and an empty count. Nothing from the prefix gets counted twice.
Sampling only affects performance, including on a nonrepresentative
prefix. The proof makes no statistical assumption about input data.

The [short counter assumptions](../README.md#checked-short-literals)
still apply. In particular the proof trusts the restricted C and
intrinsic semantics, little-endian AArch64, 64-bit ABI, preprocessor,
compiler and linker. The exact [adapter](router.h) renames only
`count_five` during each include. The include environment must resolve
the captured headers with no conflicting macros. CLI parsing, dispatch
into this five-byte domain, input storage and linked instructions are
outside the theorem. Lean runs at verification time.

## Apple M4 results

**KEEP production.** The kernel vote was KEEP and the whole-command
vote was PROMOTE. The private executable remains available for review.
The production source and binary were unchanged.

### Kernel

The [development runs](results/apple/pilot.jsonl) used eleven shuffled
rounds with the same C sources and headers. The order and seeds were
reconstructed from the recorded Python generator seed. These timings
are excluded from the votes. Replay checks that the kernel confirmation
seeds are disjoint from development, screening and the prior five-byte
experiment. It also checks the CLI file hashes against that earlier run.

Each row of the [screen](results/apple/run.json) uses identical tasks
and input seeds. Screen time sums the six median batch times. Apple
Clang 21.0.0 used `-O3 -fno-lto -mcpu=native` on macOS 26.5.2 arm64.
The last two host samples before screening were 84.36% and 86.51%
idle. No affinity was set.

| Candidate | Sample starts | Key positions | Screen µs | Proof s |
| --- | ---: | --- | ---: | ---: |
| [Direct control](adaptive.h) | 0 | all | 3687 | 19.66 |
| [c1](brief.h) | 512 | 0, 1 | 2757 | 16.26 |
| [c2](wide.h) | 4096 | 0, 1 | 2773 | 16.27 |
| [c3](ends.h) | 1024 | 0, 4 | 3176 | 16.33 |
| [c4](hybrid.h) | 2048 | 0, 1 | 2825 | 16.31 |

All five implementations passed 53,326 differential cases each and
verified with Lean 4.24.0. The [proofs](results/apple/proofs.txt)
took 84.84 s of the 94.09 s experiment. The screen gap
`T_fastest_verified / T_fastest_test_passing - 1` was **0%**.
The [frozen finalist](results/apple/freeze.json) counts the first 512
starts when at least 513 bytes are available. Four or more first-pair
hits select the dense loop. Otherwise three or more first-byte hits
select the pair filter. All other inputs use the first-byte filter.

| Holdout | Control µs | Adaptive µs | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Sparse | 581.5 | 133 | 4.372× | 16/16 |
| Dense | 583 | 582.5 | 1.001× | 7/16 |
| Endpoint collisions | 581 | 342.5 | 1.696× | 15/16 |
| Tail | 683.5 | 697.5 | **0.980×** | 11/16 |
| Sparse then dense | 581 | 389 | 1.494× | 16/16 |
| Moderately frequent | 583.5 | 511.5 | 1.141× | 13/16 |

The ratio of summed medians was **1.353×** with **78/96** paired wins.
The tail workload consists of 132–163 byte spans. It always takes
the small-input fallback before any sample load. Its median increased
2.05%. The 11 paired wins on that workload illustrate why the win
count and the ratio of independent medians can disagree. The latter
vetoes promotion under the declared rule.

### Whole-command confirmation

The [binary record](results/apple/cli-freeze.json) binds both plan-3
Clang `-O3` builds, the captured ledgers, compiler and timing scripts.
After rebuilding and comparing each binary with its verified CLI
build, the runner wrote this record before generating any files.
The last two host samples were 85.32% and 87.85% idle. The [raw data](results/apple/cli.json)
retains every process launch, including first-launch outliers, the
input seeds and hashes, order, rg count and both outputs.

| Fresh logs | Production ms | Trial ms | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Sparse | 6.731 | 4.736 | 1.421× | 12/12 |
| Frequent | 9.607 | 7.092 | 1.355× | 11/12 |
| Endpoint collisions | 6.744 | 4.909 | 1.374× | 12/12 |

The CLI won **35/36** pairs, with a ratio of summed medians of **1.379×**.
The [original Blood workloads](../lab/apple/adaptive/README.md) are
separate diagnostics. Neither result overrides the kernel veto.

## Reproduce

Use the [Apple setup](../../../README.md#apple-silicon) with Python 3.9+
and patch. From a fresh checkout run

```sh
export LEAN="$(elan which lean)"
make
make adaptive-check
make -C examples/blood adaptive-candidate
make -C examples/blood replay-adaptive
```

The [check](check.sh) rebuilds the source manifest and uses a new public
verification directory for each attempt. It checks that a one-byte
overread, partial block, out-of-range key, mismatched key, skipped
prefix, oversized threshold, changed include binding and lost carry
in an unused variant each fail with the expected diagnostic and no
success receipt. It runs every valid header with an independent
line-splitting oracle, scalar code and all four callees, both optimized
and with ASan/UBSan. It covers exact-length buffers, threshold crossings,
misleading prefixes, overlaps, final unterminated lines and random bytes.
The [routing test](routes.c) separately substitutes test-only return
values at the four call sites. It checks which branch actually runs
on 1,134 threshold cases per selector, including the final lane of the
sample. It also checks that each call sees the original pointer, length
and key. The trial executable uses the full verified callees.

The candidate target applies only [the dispatch patch](dispatch.patch)
in a new directory under `build/`. It prints the path of the executable.
It checks the archived selection and current sources, then recompiles
from a new verified snapshot. The ordinary `examples/blood/build/cgrep`
stays in place. Replay checks manifests, reconstructs the selected
header and dispatch, regenerates the CLI input hashes and counts, and
rescores the kernel, command and Blood measurements. Replay on its own
does not rerun Lean or execute the saved binaries.

### Run a new comparison

Use a Git checkout with `7f595fd` in history and a quiet Apple Silicon
host. The process gate checks production against that commit. Avoid
replacing the verifier between the optimizer and the trial build.

```sh
set -eu
export LEAN="$(elan which lean)"
make
make -C examples/blood HOST_CC=clang check
log=$(mktemp)
python3 toolchain/optimize.py examples/blood/adaptive/optimize.json \
    --target apple-silicon --budget 300 >"$log"
run=$(head -1 "$log")
python3 toolchain/optimize.py --replay "$run"
make -C examples/blood ADAPTIVE_RUN="$run" adaptive-candidate >"$log"
cli=$(sed -n 's/^Trial CLI in //p' "$log")
test -x "$cli"
python3 examples/blood/compact/review.py confirm --previous --kernel "$run" --cli "$cli"
```

The [stage](stage.py) only accepts the optimizer's frozen, verified
finalist. It can advance that build for diagnostics after a kernel KEEP.
The [process decision](process.py) can only authorize promotion when
both stages voted PROMOTE. A local optimizer directory retains all
inputs, binaries, receipts and full logs. The checked-in records retain
the hashes, raw data and logs with local paths shortened. These are
experiments on reviewed sources in a trusted build directory.
