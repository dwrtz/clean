# Matched M4 schedulers and file descriptor handoff

**KEEP the [released M4 executable](../overlap/README.md).** The best
challenger, `direct4`, won 49/96 fresh pairs. Elapsed speedup was
1.006× and CPU speedup was 1.008×. The flat and skewed trees regressed.
The [decision](results/holdout/result.json) preserves the four-worker
M4 target and leaves the generic six-worker CLI unchanged.

## Reproduce the result

On arm64 macOS run these commands from the repository root. They need
Lean 4.24.0, Python 3, patch, sha256sum, jq, awk and Clang. They work
without a Blood SDK, benchmark corpus or fresh holdout.

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make -C examples/blood prove-handoff replay-handoff
```

The proof target builds CLean as needed. It checks the pinned contracts,
three scalar unit mutations and three real header mutations, rebuilding
the input ledger for each. A rejection only counts at the named Lean
arithmetic obligation with no verification receipt. The root target
`make handoff-check` runs just the scalar units and ownership model
within the restricted PATH of `check-isolated`.
The replay target checks the raw samples, reconstructs
each source ledger and recipe, runs the negative evidence tests, regenerates
the synthetic input hashes, replays the checked decision and prints both
Blood comparisons.

For a fresh project proof of the selected arm with the recorded compiler,
Lean 4.24.0, rg and jq, use

```sh
make
make -C examples/blood build/cgrep build/tune-replay
(cd examples/blood && python3 lab/apple/handoff/contest.py reproduce --arm direct4)
```

Use `make -C examples/blood reproduce-handoff` for all five. This also
reruns the native tests and checks each executable against its timed hash.
With the original compiler corpus available, add
`python3 lab/apple/handoff/record.py --corpus` from `examples/blood` to
regenerate all reference outputs, including those of the spent holdout.

A Git export of `70d648d` reproduced the exact executable, normalized
proof log and checked snapshot for all five alternatives. Each passed
its native tests again. Verification times in that export ranged from
109.210 to 132.058 seconds while other tests were running. A separate
clean export of `8d65ae1` passed the combined proof and replay command
above. The live job correctly became stale when the isolated suite
rebuilt the verifier. The archived evidence remains replayable.

## What changed

The [previous comparison](../overlap/README.md) estimated a 4.87%
verification gap using absolute times from separate screens. The
production control moved between them. This run put the exact earlier
`batch4`, `burst` and M4 executables into the same rotation. Two variants
kept the earlier claim loop, copying one item at a time until the queue
fell below six or the local batch reached four. Two used the M4 bulk
claim, reserving work for idle peers. Each pair compares immediate
publication with publishing groups of up to four. The two claim policies
also differ in how they cap worker count and copy the batch.

The [new C patch](open.patch) makes the directory walker responsible for
opening every file (`opened`) or every third file (`mix`). It publishes a
copied path and a tagged, owned descriptor. If the queue is full it
consumes the descriptor locally. A consumer checks the tag before any
path offset calculation and closes the file even on failure. Each worker
drains its remaining jobs after a scan error. Results stay private until
all workers join. The rest of the CLI, including the numbered single-worker
path, is unchanged.

### Public comparison

The [protocol](protocol.md) and candidates were committed in `0cf669d`
before timing. The [runner](match.c) rotates the six freshly launched
commands through every position and predecessor. For all 576 recorded
processes and 48 warmups it checks sorted stdout against rg, preserving
duplicates. Each time column is in milliseconds. T is the geometric mean
of the four task medians. Wall and CPU use median within-round ratios
against M4, then a geometric mean across tasks. Values above one favor
the alternative. Proof seconds are elapsed verification time, excluding
tests. Up to three builds ran concurrently, separately from timing.

| Arm | pub fn | VM_MAX_BYTES | Flat | Skew | T | Wall | CPU | Proof s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| M4 | 19.891 | 18.468 | 11.168 | 11.588 | 14.766 | 1.0000 | 1.0000 | prior |
| burst | 19.719 | 18.321 | 11.151 | 11.390 | 14.636 | 0.9979 | 1.0029 | 62.55 |
| batch4 | 19.590 | 18.664 | 11.197 | 11.545 | 14.745 | 0.9969 | 0.9971 | 51.68 |
| direct4 | 19.586 | 18.548 | 10.918 | 11.428 | 14.591 | 1.0136 | 1.0070 | 60.50 |
| opened | 34.381 | 33.830 | 19.145 | 20.093 | 25.863 | 0.5712 | 1.1040 | 67.93 |
| mix | 19.898 | 18.758 | 10.976 | 11.560 | 14.752 | 1.0079 | 1.0198 | 57.93 |

The [raw rotation](results/matched.csv) and [scores](results/screen.json)
put `direct4` first. The old `batch4` advantage did not repeat. The
fastest test-passing executable also passed its project proof and
matched the rebuilt binary byte for byte. The matched project
verification gap was **14.591 / 14.591 − 1 = 0%** across these six arms.
The scope of that receipt is described below.

Here are the direct within-round comparisons. Ratios divide the first
arm's time by the second's. The wins belong to the second arm. Switching
to immediate publication moved wall time by at most 0.21% in these
comparisons. The earlier claim loop led with immediate publication,
but that small lead did not hold up in confirmation.

| Change | From | To | Wall | CPU | Wins |
| --- | --- | --- | ---: | ---: | ---: |
| Publish immediately, old claim | batch4 | direct4 | 1.0005× | 0.9964× | 51/96 |
| Publish immediately, M4 claim | burst | M4 | 1.0021× | 0.9971× | 50/96 |
| Use M4 claim with batches | batch4 | burst | 1.0009× | 1.0094× | 52/96 |
| Use M4 claim with immediate publication | direct4 | M4 | 0.9866× | 0.9931× | 38/96 |

### Fresh holdout

The [pair freeze](results/holdout/freeze.json) binds both executables,
the runner, the public selection and hashes of the proof and test
records. Only then were [new seeds](results/holdout/seeds.json) drawn
from a range disjoint from previous experiments. The [96 pairs](results/holdout/direct4.csv)
alternate order. Input generation and output checks are outside timing.

| Tree | M4 ms | direct4 ms | Paired wall | Paired CPU | Wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Wide | 11.536 | 11.391 | 1.0262× | 1.0089× | 13/24 |
| Nested | 14.956 | 14.679 | 1.0093× | 1.0256× | 14/24 |
| Flat | 10.840 | 10.883 | 0.9967× | 0.9859× | 11/24 |
| Skew | 11.083 | 11.134 | 0.9917× | 1.0131× | 11/24 |

The [checked policy](../../../policy.c) requires 1.02× overall wall,
1.00× CPU, worst wall at least 0.85× and 53 wins. The additional
[regression veto](../workers/confirm.py) checks both the paired ratio
and independent wall medians on each tree. The challenger missed the
wall and win thresholds and triggered both per-tree vetoes. No other
arm saw the holdout.

## Why serial opens lost

In the public `pub fn` search the producer-only version spent 25.494 ms
inside its 2,388 opens. That alone exceeded the incumbent's 19.891 ms
public median. Summed worker wait grew from 0.363 to 66.776 ms. Mix
assigned 796 opens to the producer and 1,592 to the normal path and
kept the workers busier. Neither change supplied the roughly 5 ms still
needed to halve Blood's parallel process time. The released scheduler
already spent little time waiting or moving jobs.

These are median **summed worker milliseconds** over eight runs.
The [phase probes](results/profile/phases.csv) and [call probes](results/profile/calls.csv)
ran in separate, instrumented processes after confirmation. The
[diagnostic builds](profile.py) used the same captured sources. Each
run checked 191 directory streams, 2,388 file opens and closes, and full
output against rg. The producer column counts the explicit preopens.
The normal open column includes local fallback on a full ring. The
`-j1` control uses the M4 executable's collect-first path. Call times
overlap the phase measurements, and worker times overlap each other.

| Walker | Enumerate | File I/O | Scan | Format | Queue | Wait | After retirement |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| -j1 | 3.118 | 31.968 | 10.387 | 0.865 | 0 | 0 | 0.001 |
| M4 | 4.564 | 48.340 | 10.816 | 0.943 | 0.230 | 0.363 | 0.097 |
| burst | 4.186 | 47.111 | 10.723 | 0.955 | 0.166 | 0.351 | 0.071 |
| batch4 | 4.351 | 47.050 | 10.745 | 0.994 | 0.154 | 0.345 | 0.074 |
| direct4 | 4.354 | 47.005 | 10.682 | 0.951 | 0.212 | 0.271 | 0.077 |
| opened | 3.621 | 37.925 | 12.026 | 0.966 | 2.566 | 66.776 | 0.116 |
| mix | 4.150 | 48.117 | 10.726 | 0.957 | 0.301 | 1.165 | 0.076 |

| Walker | Open subdirectories | Normal opens | Producer opens | Read | Close file |
| --- | ---: | ---: | ---: | ---: | ---: |
| -j1 | 1.596 | 22.942 | 0 | 8.609 | 0.639 |
| M4 | 2.565 | 34.135 | 0 | 9.418 | 0.978 |
| burst | 2.653 | 36.352 | 0 | 10.378 | 1.004 |
| batch4 | 2.725 | 38.261 | 0 | 11.192 | 1.050 |
| direct4 | 2.593 | 36.054 | 0 | 10.168 | 1.042 |
| opened | 1.886 | 0 | 25.494 | 10.873 | 1.188 |
| mix | 2.427 | 23.392 | 10.865 | 9.320 | 1.026 |

## Proof scope and assumptions

Each [captured project](results/proofs/) retains the short-literal and
other existing units. The directory searches use a different scanner.
CLean checks translated C scalar units, type checks the pinned Lean
proofs and audits axioms. Recompilation compares each selected CLI to
its timed hash. The CLI needs no proof machinery, instrumentation or
interpreter. A digest establishes identity only.

* [Legacy](Legacy.lean) checks the number of copies and the continuation
  condition on every step of the old bounded do-while loop. The trusted
  [extractor](recipes.py) accepts a fixed loop body and a small grammar
  of thresholds. For step i it reduces the comparison after decrement
  to `ready >= threshold + i`. This produces a separate verification
  input, [legacy.c](results/proofs/direct4/legacy.c), outside the binary.
  The active-aware variants retain the existing [Claim](../overlap/Claim.lean)
  proof. All variants retain [Slots](../stream/Slots.lean) and the
  [abstract queue](../workers/WorkQueue.lean).
* [Transfer](Transfer.lean) checks the C helpers actually called in
  `opened` and `mix` for returning an active slot and subtracting a
  claimed batch. It proves the residual count and the positions and
  disjointness of the unclaimed suffix under the input bounds.
* [Ownership](Ownership.lean) models one token per successful producer
  open, including local fallback. Tokens distinguish reused descriptor
  numbers. The model conserves multiplicity, limits producer, queued
  and claimed tokens to 1, 64 and 16, and has a decreasing natural
  measure and an available step in every live safe state. A completed
  run closes each initially unique token once. This abstracts away
  borrowed directories, unsuccessful opens and scheduling fairness.
* An additional [source check](gate.py) after the vote projects the
  release, wait, return and claim decision from the captured M4 and
  `direct4` headers. It checks that the same guard occurs in both
  batched variants. [Gate](Gate.lean) proves that a valid return
  removes one worker, a live peer forces another wait on an empty
  queue, and a job permits a claim. A wake rechecks the predicate
  under the lock. A returning worker must own a live slot. The check
  also specifies the unsigned result if this precondition is broken.
  The source suite edits the wait predicate, subtracts two workers or
  changes the reserve from six to five in actual headers, regenerates
  the projections and manifests and requires the corresponding proof
  failure. These additional checks had no role in selecting the winner.

The extractor and the mapping of these restricted C fragments to scalar
inputs are trusted. Other control flow, including calls into these
helpers, path copies, lifetime discipline, pthread synchronization,
scheduling, allocator, I/O, Darwin ABI, compiler and linked instructions
remain outside these proofs. The model requires an immutable finite
tree and eventual progress by threads and filesystem calls. No proof
here connects all pthread executions to the abstract transition systems.

The [native checks](../stream/native.py) force a live producer with an
empty queue and force the one-worker ring full. In the intentionally
broken [direct4 run](results/proofs/direct4/stress.json), three workers
retired early and the producer subsequently published five jobs.
With the wait intact, no worker retired early. The suite also exercises
remaining batch sizes, differential tests, ASan, UBSan and five TSan
walks per alternative. The [descriptor probes](handles.py) instrument
both new versions, matching each descriptor to its path through
publication, claim, scan and close. One and four workers traverse 449
files. Injected open, read and close errors must release every tracked
file and leave stdout empty. The simulated close error occurs after
the real close. See the [opened](results/proofs/opened/handles.json)
and [mix](results/proofs/mix/handles.json) records.

## Blood challenge

[Per-workload tables](BLOOD.md) include the original and four-way
bbench runs and the 20-workload process suite. Against the M4 control,
the challenger exceeded 2× versus Blood on **1/20** process workloads
and **0/12** bbench tasks. With the reviewed main port as control the
same challenger cleared **2/20** and **0/12** respectively. No changes
were made to the public runners or the shipping binaries. Timing
differences between the two runs are visible even on identical JSON
code. Earlier Linux observations remain [separate](../README.md).

## Run a new comparison

Follow the [pinned SDK instructions](../README.md#reproduction) through
`make upstream` in a Git checkout with `c024b2c` in its history. From
`examples/blood`, use a new job directory.
Before each timed stage run `top -l 3 -s 1 -n 0` and check the last
two readings against the [protocol](protocol.md). Save the readings for
review. The commands below create a new experiment and consume its
holdout once. Keep the machine free of proof builds while timing.

```sh
set -eu
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make target-tools baseline m4
job="$(mktemp -d "$PWD/build/handoff.XXXXXXXX")/run"
lab=lab/apple/handoff
python3 "$lab/contest.py" prepare "$job"
python3 "$lab/contest.py" screen "$job"
python3 "$lab/contest.py" verify "$job"
python3 "$lab/contest.py" confirm "$job"
python3 "$lab/record.py" --export "$job" --dest "$job/export"
arm=$(jq -r .selected "$job/holdout/freeze.json")
sh adaptive/blood.sh "$job/holdout/$arm" "$job/holdout/stock"
python3 "$lab/profile.py" --collect "$job"
sh adaptive/blood.sh "$job/holdout/$arm" build/before/cgrep
```

The export contains the public rotation, verification and confirmation.
The two Blood commands each print their own output directory. The
diagnostic files remain under `$job/profile`. A newly measured decision
never changes `build/m4` automatically.
