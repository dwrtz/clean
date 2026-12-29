# Bounded work sharing for numbered searches

**KEEP the production walker.** The shared queue won 86/96 held-out
pairs and reduced elapsed time on all four trees. Its 1.049× elapsed
speedup cost 3.23% more CPU. The unchanged policy vetoed the rewrite.
The production executable and its verified counter are unchanged.

See [the per-workload Blood comparison](#direct-blood-comparison) or
[replay the decision](#replay). This is a new Apple M4 experiment on
2026-12-29. The [earlier Linux scores](../README.md#historical-observations)
and all earlier Apple measurements are separate.

## Decision rule fixed before screening

Start at Apple production `19ed55d`. Keep `-j1`, sorted searches and
counts on the original walker. For unsorted parallel numbered output,
compare the [bounded queue](queue.patch) with a directory-only version
of the same code. Use the original plan 3, six-worker limit, scanner,
file reader and output staging. No link-count priority in either trial.

Use [the existing process timer](../../../tune/loop.c), with two warmups
and balanced order in every comparison. Each invocation starts a new
strict cgrep and writes to a drained pipe. Compare complete sorted rows
including multiplicity with rg outside the timer. Screen on the public
compiler tree with `pub fn` and `VM_MAX_BYTES`, then on fixed flat and
skewed trees with `pub fn`. Select the higher geometric mean of the
four median paired elapsed ratios over six pairs each.

Verify the selected build and run adversarial scheduling and output
checks. Freeze the rebuilt executable and the incumbent before drawing
fresh seeds for four [new trees](trees.py). Run 24 pairs each for wide,
nested, flat and skewed trees. Require the [checked promotion policy](../../../policy.c)
of at least 1.02× geometric mean elapsed speedup, at least 1.00× CPU,
at least 53/96 wins and worst paired median at least 0.85×. Also veto
any individual wall median regression (paired or independent), incomplete evidence, proof or
test failure. A passing directory vote still requires review of the
unverified native scheduler and existing paths before shipping.
Do not use the confirmation trees for search or retry. Report the
two uncached Blood suites separately from this decision.

## Where workers stop

The production numbered walker constructs its file list before any
worker starts. No worker can enqueue a new directory. The original
[experimental queue](../scheduler.h) lets workers publish children.
I repeated its two independent switches on the compiler corpus, holding
the scanner and query (`-n 'pub fn'`) fixed. Each process scanned 2,388
files (103,357,273 bytes) and returned the same 16,120 rows as rg.
The [pilot data](results/profile.csv) includes 14 timed and four instrumented
runs per row after discarding warmups. Elapsed medians use only the timed
runs. Events sum over all 18 runs.

| Pilot | Workers | Elapsed ms | Retired with producers | Subsequent directory publications |
| --- | ---: | ---: | ---: | ---: |
| Single | 1 | 48.267 | 0 | 0 |
| Production | 6 | 25.918 | 0 | 0 |
| Retire on empty | 6 | 23.927 | 90 | 2 |
| Wait for producers | 6 | 24.125 | 0 | 0 |
| Retire, link-count priority | 6 | 23.978 | 90 | 0 |
| Wait, link-count priority | 6 | 24.056 | 0 | 0 |

Waiting prevented early exits. It cost 0.198 ms without link-count
ordering and 0.078 ms with it in this sample. No speedup from waiting
alone was demonstrated. In the forced interleaving the sole producer
pauses until a peer sees an empty queue. Immediate retirement caused
five early exits and a later directory publication with either ordering.
Waiting prevented both events.

## Rewrite and screen

The trial puts the opened root into a 64-slot ring. Each queued path
owns its bytes. The consumer claims a directory or up to four adjacent
files and counts as active until it has processed its whole batch.
It scans locally if it cannot publish. Directories can fill the ring,
regular files can enter only with fewer than 24 pending entries.
No worker waits for space. Idle workers wait while another worker
could publish, then stop when the ring and active count are both empty.
The last producer wakes all sleepers. Results stay private until every
worker succeeds.

The two [screen variants](screen.py) differ only in whether workers
can publish regular files. Elapsed ratios are medians of production
time divided by candidate time for paired processes. Higher is better.

| Candidate | Compiler `pub fn` | Compiler `VM_MAX_BYTES` | Flat | Skew | Geometric mean | CPU ratio | Wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Directories only](results/directories.csv) | 1.082 | 1.104 | 0.585 | 0.697 | 0.835 | 1.548 | 12/24 |
| [Directories and files](results/shared.csv) | 1.079 | 1.090 | 1.015 | 1.027 | 1.052 | 0.978 | 22/24 |

Only one worker can handle the files of a flat tree in the first
version. It lost all 12 flat and skewed pairs. The [screen winner](results/screen.json)
advanced to verification and confirmation. This experiment leaves the
literal kernel and its specification fixed. It measures scheduler
performance, so these two scores do not estimate a kernel verification gap.

## What verification covers

[WorkQueue.lean](WorkQueue.lean) models each job as ownership of a
finite sequence of discovery and processing tokens. Nine declarations
cover distinct ring positions, head advancement, bounds, conservation
of each token's multiplicity, a decreasing natural number, publication
into an empty queue, quiescence, progress and completed runs. The
machine assumes a finite stable tree, complete enumeration and successful
operations. The progress theorem supplies an available transition.
Liveness of native threads also requires scheduling and returning calls.

[Staging](stage.py) applies the patch to a private tree, adds the model
to the public CLean project and checks the same scalar and SIMD
obligations as production. The [captured inputs](results/candidate.sha256)
differ from [production](results/production.sha256) only in `tree.h` and
the extra Lean module. The generated Search C was identical and the
finalist executable matched the screen byte for byte. Verification took
41.05 seconds. The [proof log](results/proof.txt) and
[checkout list](results/checkout.sha256) shorten local paths.
The [frozen metadata](results/holdout/freeze.json) records the original
log digest, proof cost, [audit](results/queue-audit.txt), source and
executable digests. The [receipt](results/receipt.txt) reports the unit
count. A digest alone does not establish a proof.

The scheduler proof covers the abstract transitions. CLean does not
translate this pthread code or prove its correspondence to those
transitions. Race freedom, path lifetimes, syscall behavior, fallback,
thread progress, the compiler, ABI and linked instructions remain
outside this proof. No timing instrumentation or proof code enters the
timed CLI. The [counter guarantees](../../../README.md#checked-short-literals)
are unchanged.

- The [model tests](check.sh) regenerate manifests and require Lean to
  reject overfilling, dropping a job and premature retirement in the
  relevant proofs without issuing a receipt.
- [Stress tests](stress.py) forced a live producer and an empty ring.
  With waiting disabled five peers retired and three jobs arrived later.
  With waiting enabled there were no early exits. A simulated single
  available worker took 331 local fallbacks and claimed 175 queued jobs.
  All runs drained the ring with no active workers left.
- [Native tests](results/stress.txt) compared 24 additional traversals to
  rg, ran the grep and tree suites and exercised the tree under ASan
  and UBSan. A [separate TSan build](results/tsan.txt) passed five more
  traversals. These checks sample executions and cannot rule out races.

## Held-out vote

[Confirmation](confirm.py) fixed the verified CLI and production hashes
before drawing four [independent seeds](results/holdout/seeds.json).
Each [new input](results/holdout/inputs.json) has 1,536 files. All
[96 paired timings](results/holdout/shared.csv) include fork through
exit, output drainage and child user plus system CPU. CPU and elapsed
ratios each summarize pairs. The first two timing columns are separate
medians and their quotient can differ from the paired ratio.

| Tree and query | Production ms | Trial ms | Elapsed ratio | CPU ratio | Wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Wide, `pub fn` | 19.073 | 17.993 | 1.056 | 0.972 | 22/24 |
| Nested, `VM_MAX_BYTES` | 26.642 | 24.993 | 1.063 | 0.910 | 23/24 |
| Flat, `Lineage` | 16.876 | 16.395 | 1.031 | 1.008 | 22/24 |
| Skewed, `pub struct ` | 16.788 | 16.150 | 1.045 | 0.987 | 19/24 |

The [checked vote](results/holdout/result.json) passed elapsed, worst
case and wins. Its 0.968716 CPU ratio fell below 1.00. Inverting that
ratio gives a 3.23% increase. The nested tree had the largest CPU cost.
These four trees are spent and cannot be used for a later confirmation.

## Phase measurements

The [diagnostic builds](results/phase-builds.json) repeat the public
compiler `pub fn` search. These are medians over [six instrumented runs](results/phases.csv)
per mode, separate from all votes and the pilot. Each entry sums
exclusive wall milliseconds across threads. Threads overlap, so these
columns cannot be added to get elapsed time or interpreted as CPU time.

| Walker | Enumeration | Open/read | Scan | Format | Queue | Waiting | Retired |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Single | 2.902 | 30.350 | 9.959 | 0.856 | 0 | 0 | 0.001 |
| Production | 2.876 | 96.907 | 12.820 | 1.153 | 0 | 0 | 0.386 |
| Shared | 9.220 | 94.499 | 12.950 | 1.194 | 0.301 | 0.338 | 0.207 |

Enumeration includes opening directories. File I/O includes closing and
buffer management. Format writes to private storage. Queue includes
locking and job transfer, waiting covers the condition variable and
retired measures time from worker completion to the last join.
Opening and reading dominate. Enumeration increased by 6.344 summed
milliseconds while queue operations and waits together took about
0.64 ms. The trial opened 38 to 71 files per run by full path and the
rest relative to an open directory. These measurements suggest examining
path lookup and traversal work next. They cannot attribute the additional
CPU time to a specific syscall.

## Direct Blood comparison

These public workloads have no vote. The challenger reached 2× on
**2/20 process workloads** (1.439× geometric mean) and **1/12 bbench
tasks** (1.300×). The suites overlap. None of the directory tasks
reached 2×. The two process passes were `dependencies` and `dense_count`.
The bbench pass was `jq_select`. All three exercise unchanged code.

The [host](results/host.txt) was an Apple M4 with ten logical CPUs,
arm64 NEON, Darwin 25.5.0, macOS 26.5.2, Apple Clang 21.0.0 and
Lean 4.24.0. The last two idle samples were 92.33% and 90.80% before
the comparison. This measures pre-run load only. No affinity was set.
[Plan 3 and flags](results/screen-freeze.json) were held fixed.
[The binaries](results/plain/host.txt) include the frozen cgrep pair,
an identical cjq in both arms, source-built bgrep 0.1.9 and bjq 0.1.2
from [the pinned revision](../../../compiler.sh), rg 16 and jq 1.7.1.

The original harnesses use strict mode, full output parity and fresh
processes with the original worker limits and sinks. The OS page cache
may be warm. No index, saved file list, grouped queries, persistent
application cache or preprocessing is included. Ratios use unrounded
medians. The [process harness](results/plain/samples.csv) used two
warmups and 16 balanced rounds with drained pipes. For both `compiler`
(`pub fn`) and `rare` (`VM_MAX_BYTES`), the trial beat production in
all 16 pairs. Median CPU time rose from 128.811 to 133.030 ms and
127.362 to 131.133 ms respectively.

| Process workload | Production ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 10.627 | 10.740 | 21.799 | 2.030× |
| `dev_names` | 11.235 | 11.150 | 10.077 | 0.904× |
| `arch_count` | 11.174 | 11.196 | 10.307 | 0.921× |
| `lib_count` | 7.733 | 7.856 | 12.743 | 1.622× |
| `edge_lines` | 15.320 | 15.357 | 22.805 | 1.485× |
| `dense_count` | 15.267 | 15.481 | 71.996 | 4.651× |
| `error_count` | 5.466 | 5.604 | 6.669 | 1.190× |
| `big_packages` | 8.368 | 8.343 | 10.183 | 1.221× |
| `package_fields` | 9.377 | 9.420 | 13.313 | 1.413× |
| `sections` | 8.379 | 8.441 | 11.009 | 1.304× |
| `slow_nodes` | 10.104 | 10.176 | 12.386 | 1.217× |
| `sensor_fields` | 11.110 | 11.037 | 14.802 | 1.341× |
| `log_regex` | 13.172 | 13.190 | 15.191 | 1.152× |
| `array_filter` | 9.453 | 9.435 | 17.080 | 1.810× |
| `log_count` | 12.048 | 12.057 | 15.633 | 1.297× |
| `json_levels` | 9.540 | 9.538 | 17.943 | 1.881× |
| `json_select` | 9.439 | 9.489 | 18.862 | 1.988× |
| `tiny_files` | 88.136 | 87.980 | 104.368 | 1.186× |
| `compiler` | 27.285 | 25.062 | 29.778 | 1.188× |
| `rare` | 26.521 | 24.280 | 29.748 | 1.225× |

The [original bbench run](results/plain/bbench/samples.jsonl) used
three warmups and ten samples per program. The last three columns
come from a separate [four-program control](results/with-main/samples.jsonl)
which adds production. Its timings do not contribute to the score.
The `compiler` bbench task is single-worker and retains the original
walker. `code`, `name` and `rare` use the parallel path.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control production ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.816 | 14.620 | 1.141× | 12.551 | 12.527 | 14.361 |
| `jq_array` | pipe | 8.987 | 16.468 | 1.833× | 8.737 | 8.958 | 16.208 |
| `jq_levels` | pipe | 9.107 | 17.285 | 1.898× | 9.135 | 9.086 | 17.418 |
| `jq_select` | pipe | 9.127 | 18.385 | 2.014× | 9.260 | 9.370 | 18.797 |
| `regex_count` | null | 11.540 | 14.916 | 1.293× | 11.559 | 11.639 | 14.863 |
| `error_latency` | null | 9.444 | 9.277 | 0.982× | 9.331 | 9.582 | 9.303 |
| `literal` | pipe | 5.477 | 6.835 | 1.248× | 5.470 | 5.741 | 6.980 |
| `tree` | null | 87.661 | 104.625 | 1.194× | 85.708 | 87.451 | 105.281 |
| `compiler` | pipe | 49.966 | 45.522 | 0.911× | 49.301 | 49.469 | 45.115 |
| `code` | null | 24.265 | 28.107 | 1.158× | 25.901 | 24.074 | 28.540 |
| `name` | null | 24.105 | 29.057 | 1.205× | 25.876 | 23.850 | 29.056 |
| `rare` | null | 24.112 | 29.249 | 1.213× | 25.624 | 23.700 | 29.004 |

### Control against the reviewed main

The [additional comparison](MAIN.md) uses the Apple port of local
`main` at `c024b2c`, the starting point for this branch. Production
is the more recent Apple incumbent at `19ed55d`. Both comparisons
use exactly the same challenger. Fetched `origin/main` at `ce0be1b`
includes the experimental Linux changes. Its `cgrep.c` includes
`immintrin.h`, which Apple Clang rejects for arm64, and its walker
uses Linux directory records. No run here represents that Linux build.

## Replay

From the repository root on Apple Silicon, with Lean 4.24.0, Apple
Clang, Make, Python 3, sha256sum, patch, rg, jq and awk installed, run

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
make workers-check
make -C examples/blood replay-workers
make -C examples/blood reproduce-workers
```

`workers-check` runs the model and three negative tests. `replay-workers`
needs no fresh timings, compiler corpus, Blood installation or Lean
build. It checks the [archive](results/manifest.sha256), reconstructs
both patches, rehashes the proof inputs, regenerates synthetic trees in
memory, replays the C judge, exercises [negative tests](test_replay.py)
and reprints both comparisons. `reproduce-workers` additionally needs
the recorded compiler and target to match binary hashes. It runs the
public project verifier, checks both executables, generated C and audit,
then runs the [native stress suite](stress.py) including ThreadSanitizer
in an isolated build. Rebuilding does not replace the production CLI
with the trial.

For the optional independent output check, fetch the pinned compiler
corpus (needs curl and tar), regenerate the synthetic files on disk and
recompute all eight sorted rg outputs. Run from `examples/blood`.

```sh
sh compiler.sh
python3 lab/apple/workers/replay.py --corpus
```

## New measurements

Use a quiet Apple Silicon host and the same environment variables as
above. Run the following from `examples/blood` after `make` in the
repository root. The second stage is expensive. It creates a private
project and writes `trial/proof.log`. The last confirmation command
accepts a new job only once. Allow the tests to finish before timing.

```sh
set -eu
make check build/tune-replay
sh compiler.sh
s=lab/apple/workers
python3 lab/apple/profile.py --test
python3 lab/apple/profile.py
log=$(mktemp build/screen.XXXXXXXX)
python3 "$s/screen.py" >"$log"
job=$(head -1 "$log")
winner=$(jq -r .selected "$job/screen.json")
python3 "$s/stage.py" "$job"
cli="$job/trial/examples/blood/build/cgrep"
python3 "$s/stress.py" "$cli"
python3 "$s/stress.py" "$cli" --tsan
python3 "$s/confirm.py" "$job"
python3 "$s/phases.py" "$job"
```

For the optional source-built Blood suites, first follow the
[pinned SDK instructions](../README.md#reproduction) through `make upstream`.
Keep the same shell and working directory. The second control also
requires `c024b2c` in Git history. Each invocation writes to a new
`build/compare-adaptive.*` directory.

```sh
make target-tools
sh adaptive/blood.sh "$job/holdout/$winner" "$job/holdout/stock"
make baseline
sh adaptive/blood.sh "$job/holdout/$winner" build/before/cgrep
```
