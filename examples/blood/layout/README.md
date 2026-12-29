# Protecting short literal counts on Apple Silicon

## Rules fixed before candidate timing

The incumbent is the compact five-byte CLI from `be28ad2`. The
[reference](../ShortSpec.lean), permitted spans, scalar suffix, older
NEON helpers, compiler plan and five-byte selector are unchanged.
The new [C proposal](pairwise.h) uses one 64-bit NEON reduction per
predicate in the one-to-four-byte loop. The [control](packed.h)
calls the two-half scanner. No assembly control is eligible.

* [Kernel](optimize.json) uses six screen rounds and 24 fresh pairs
  each for the four literal widths and a short four-byte tail case.
  Require the exact public proof and differential tests before
  freezing a challenger. Use the existing project optimizer's rule
  of at least 1.02× by sums of medians, 70% paired wins and no
  workload median slowdown.
* Rebuild that one finalist in a private CLI with plan 3-o3. Freeze
  both binaries, verified ledgers, proof receipts, generator and
  protocol before generating any CLI holdout. Start a fresh process
  with `--strict-fast -j1 -c`, drain its output and check it against
  rg. Use 32 alternating pairs per task with independent files
  and shuffled task order. Require the same thresholds on generated
  package rows for `l`, `li`, `lib` and `libc`.
* Protect the previous sparse, frequent and endpoint-collision
  `ERROR` scans. Each protected workload must avoid a median
  slowdown. Also require the eleventh smallest paired speed ratio
  out of 32 to be at least 1/1.03 for each. Under independent
  pairs this is a conservative one-sided 95% lower confidence
  bound on the population median. It vetoes noisy evidence even
  when the observed medians favor the challenger.
* Each veto or incomplete stage means KEEP. There is one vote per
  stage. No reranking or retry with confirmation inputs. The public
  Packages file, placement diagnostics and two Blood suites have
  no vote.

## Decision on Apple M4

**KEEP the current cgrep.** The one-lane rewrite won the kernel vote by
1.149×. The CLI improved by 1.041× over the four short-count tasks but
won only 78/128 pairs. The rule requires 90. Two five-byte workloads
had slightly slower medians and failed the uncertainty check. These
small differences alone do not establish a real slowdown. The original
one-to-four-byte scanner and compact five-byte dispatch remain installed.
The [independent Blood comparison](../lab/apple/layout/README.md)
does not change this decision.

The working branch started this experiment at `be28ad2` on Apple M4
with 64-bit little-endian arm64 NEON, Darwin 25.5.0, Apple Clang
21.0.0 (clang-2100.1.1.101) and Lean 4.24.0. Fetched main was
`ce0be1b`. The [CPU samples](results/apple/idle.txt) before screening
and process confirmation showed 93.56% / 92.30% and 87.89% / 89.74%
idle. Nothing pins a core or excludes other work on macOS. Files may
be resident in the OS cache.

### Investigating the earlier regression

The [previous comparison](../lab/apple/compact/README.md) measured
a 9.3% slowdown on `lib_count` when the five-byte scanner shipped.
The three-byte routine moved 36 bytes. Both archived binaries were
available and their hashes were checked. A fresh comparison with
`--strict-fast -j1 -c lib` on the original 56,634,892-byte Packages
file gave a median paired advantage of **0.33%** to the older binary
(13/24 wins). Both counted 184,195 matching lines. The 9.3% loss
did not repeat and the cause remains unresolved.

[Placement controls](diagnose.py) reassembled the current Clang
output with 128 bytes of unreachable padding split around
`_count_short`. The zero-offset control has all 128 bytes after
the routine. Within this family the script checks all other named
text addresses with nm and the disassembled instructions with otool,
normalizing internal branch destinations and stripping trailing
padding. Adding 92 bytes restores the earlier address modulo 128.
These builds are diagnostics only. No assembly was submitted for
verification or used for promotion.

Each column shows the median paired baseline time divided by the
row's time and the row's wins out of 24. The production comparison
uses the shipping compact CLI as baseline. All padding rows use
the zero-offset assembly control to hold other addresses fixed.
Each round rotates execution order. Each count is checked against rg.

| Counter | Address mod 128 | [Generated rows](results/apple/layout.json) | [Original file](results/apple/original.json) |
| --- | ---: | ---: | ---: |
| Before five-byte dispatch | 104 | 1.019× · 14 | 1.003× · 13 |
| Shipping compact CLI | 12 | baseline | baseline |
| Control +0 | 12 | baseline | baseline |
| Control +92 | 104 | 1.018× · 14 | 0.971× · 9 |
| Control +20 | 32 | 0.995× · 12 | 1.000× · 12 |
| Control +52 | 64 | 1.003× · 13 | 1.045× · 15 |
| Control +84 | 96 | 1.000× · 12 | 1.010× · 13 |
| Control +116 | 0 | 1.027× · 14 | 1.022× · 16 |

The +92 change reversed direction across inputs. This evidence gives
no reason to ship a padding or alignment change. The direct tests
use fresh child processes with a drained pipe. They isolate one
search, while the full Blood harness interleaves more programs.

### What the source proof adds

[layout.clean](../layout.clean) extends [compact.clean](../compact.clean)
without changing its obligations. The grammar in
[PackedSource.lean](PackedSource.lean) ties the captured scalar tail,
original short loop, compact mask provider and candidate to the
[original reference](../ShortSpec.lean). A successful proof covers
all text spans shorter than 2⁶³ bytes and literal widths 1–4 with
nonzero ASCII key bytes other than LF. It counts every matching line
once, including a matching unterminated line. No padding is needed.
The candidate can choose the two reductions independently. A control
header can call the original counter.

The [proof](PackedProof.lean) uses the proven NEON pack identity for
each predicate, then transfers the finite execution of the original
scan one block at a time. The exact-span load bounds, correct width,
borrow, nonwrapping total, scalar suffix and termination come from
that execution. The [parser](PackedAgent.lean) only proposes a parse.
Lean must reconstruct the entire captured header and prove the
owner's exact conclusion. The [mutation suite](check.sh) checks
the error and absence of a receipt after rehashing. An extra shifted
byte fails the read obligation, a zero incoming borrow fails carry
preservation, reversed halves fail both ordering checks, and passing
zero to the suffix falls outside the grammar. The original
[short suite](../short/check.sh) independently exercises the high
shift and final return obligations.

The [existing trust boundary](../README.md#checked-short-literals)
applies. The owner controls the recipes, grammars, policy, tests
and holdouts. The contract assumes initialized immutable readable
spans, the stated ABI and faithful C and intrinsic semantics. It
trusts the include environment, compiler and linker. Dispatch, input
mapping, the rest of the CLI and linked instructions are outside the
theorem. The C binary contains no proof code. The runner operates in
a trusted checkout with reviewed C and Lean.

### Kernel and process evidence

Both headers passed 113,460 line-oracle cases with and without
ASan/UBSan. The tests include exact allocations, every placement
through 136 bytes, long runs of overlapping matches and random
bytes. Some random high-bit keys also exercise behavior outside
the promised ASCII domain.

The [kernel experiment](results/apple/run.json) ran at
`-std=c17 -O3 -Wall -Wextra -Werror -fno-lto -mcpu=native`.
Screen sums were 2,271.5 µs for the control and 1,951 µs for the
challenger. Both were verified, giving a **0% verification gap**
under `T_fastest_verified / T_fastest_test_passing - 1`. The
[proofs](results/apple/proofs.txt) cost 22.83 s and 22.87 s
respectively, out of 50.11 s total. The following medians are
per batch on fresh inputs after [freezing the two executables](results/apple/freeze.json).

| Kernel batch | Production µs | Trial µs | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| One byte | 313 | 235.5 | 1.329× | 22/24 |
| Two bytes | 379 | 301.5 | 1.257× | 24/24 |
| Three bytes | 445 | 373 | 1.193× | 24/24 |
| Four bytes | 521 | 450 | 1.158× | 21/24 |
| Four bytes on 128–159 byte inputs | 722 | 712 | 1.014× | 21/24 |

[The CLI freeze](results/apple/cli-freeze.json) identifies both
verified captures, unchanged generated search C, recipe, host,
executables and generator scripts. Plan 3 used
`-std=c17 -O3 -D_DARWIN_C_SOURCE -Wall -Wextra -Werror -Ibuild/verified -pthread`.
The [224 raw pairs](results/apple/cli.json) include times, seeds,
file digests, order and reference counts. Speedup divides independent
medians. The lower bound uses the ordered paired ratios, with a
minimum acceptable value of 0.971× (1/1.03 unrounded).

| Fresh process | Production ms | Trial ms | Speedup | Wins | Protected lower bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| `l` | 4.912 | 4.770 | 1.030× | 16/32 | — |
| `li` | 5.083 | 4.895 | 1.038× | 19/32 | — |
| `lib` | 5.451 | 5.238 | 1.041× | 20/32 | — |
| `libc` | 5.657 | 5.378 | 1.052× | 23/32 | — |
| Sparse ERROR | 3.988 | 4.021 | 0.992× | 17/32 | 0.958× |
| Frequent ERROR | 6.465 | 6.434 | 1.005× | 19/32 | 0.980× |
| Endpoint collisions | 4.163 | 4.165 | 0.999× | 19/32 | 0.956× |

### Replay and fresh experiments

Use the [Apple prerequisites](../../../README.md#apple-silicon),
Python 3.9+, patch, nm and otool. From the repository root run

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
make short-check layout-check
make -C examples/blood replay-layout
```

The first two proof suites issue new manifests, verify and test the
captured C and check the expected failures. Replay reconstructs the
optimizer snapshots, regenerates the holdout inputs and counts,
checks both votes and rescores the Blood records. On the recorded
M4 toolchain `python3 examples/blood/layout/reproduce.py` additionally
rebuilds the three CLIs and six assembly controls and checks their
identities. Different Apple toolchains may generate different binaries.

For a new experiment on an idle Apple Silicon host, keep the same
verifier build throughout. The following leaves production in place.

```sh
set -eu
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
log=$(mktemp)
python3 toolchain/optimize.py examples/blood/layout/optimize.json \
  --target apple-silicon --budget 300 >"$log"
run=$(head -1 "$log")
python3 toolchain/optimize.py --replay "$run"
python3 examples/blood/layout/review.py build "$run" >"$log"
pair=$(head -1 "$log")
python3 examples/blood/layout/review.py confirm "$run" "$pair" >"$log"
vote=$(head -1 "$log")
cat "$log"
```

The optimizer retains the source, proof and test logs, receipts and
executables. Pass `--candidate` to the optimizer for a different
implementation. Keep the optimizer run, CLI pair and vote directory.
For the checked-in proposal, replay the two local votes without
retiming by collecting their records in the archive layout.

```sh
python3 toolchain/optimize.py --replay "$run"
dir=$(mktemp -d)
cp "$run/run.json" "$run/run.sha256" "$run/freeze.json" \
   "$vote/cli.json" "$vote/cli-freeze.json" "$dir/"
python3 examples/blood/layout/review.py replay "$dir"
```

The first command checks local executables, receipts and proof
logs. Archive replay reconstructs the expected inputs from the
checked-in proposal and proof files and rejects a different candidate.
The committed records shorten local paths and retain artifact hashes.
The [five-byte workflow](../compact/README.md#run-another-comparison)
uses the same protection with the two sets of tasks exchanged.
