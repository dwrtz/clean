# Limiting simultaneous file opens on the M4

**PROMOTE the immediate-publication version for the M4.** On 2026-12-30
it won 95 of 96 fresh pairs against the six-worker Apple build.
Elapsed speedup was 1.282× and CPU time fell 45.0%. All four trees
improved. See [the vote](#fresh-holdout), [file open costs](#where-the-gain-came-from)
and the [uncached Blood results](#direct-blood-comparison).

## Build the M4 release

From the repository root on arm64 macOS with Apple Clang 21.0.0,
Lean 4.24.0, Make, Python 3, sha256sum, patch, rg, jq and awk, run

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
make claim-check
make -C examples/blood m4
make -C examples/blood check-m4
examples/blood/build/m4/cgrep --strict-fast -n cl_claim_spec examples/blood/lab/apple/overlap | LC_ALL=C sort
```

The build needs no benchmark corpus or Blood SDK. To check the
record without building the promoted binary, use
`make -C examples/blood replay-overlap`.

The [release command](release.py) checks the [reviewed archive digest](approved.sha256)
and recomputes the vote. It rebuilds in a private directory, requires
the same pinned inputs, proof snapshot, normalized proof log and binary
as the timed winner, then repeats the native tests before publishing
`build/m4`. The default `build/cgrep` stays available as the generic
Apple control. The M4 selection is explicit. Other chips were untested.
A different compiler or SDK may not reproduce the exact executable.
The resulting cgrep runs without a verifier, interpreter or profiler.
On the tested Mac, `otool -L` listed only `libSystem`.

A clean Git export of `4661072` reproduced both executable hashes, the
normalized proof log and all seven exploratory worker-count binaries.
Verification in that export took 134.887 seconds while the isolated
suite was running. The original proof time below was recorded before
the vote. The [release checks](test_install.py) from `32413a5` passed
on both copies.

## Protocol fixed before screening

Start at `3c81102` on the Apple branch. Keep production as the baseline.
The [directory probes](probe.c) and [worker-count controls](widths.py)
use public data only. They have no vote. On the M4 the largest jump
in directory open time came with four file openers plus the producer.
The fastest four-workload control streamed batches with four workers.

Compare two new C implementations with a [checked claim rule](Claim.lean).
Both keep up to four workers including the producer, within the original
six-worker limit. Each reserves a job per other idle worker when possible.
[One](../stream/batch.patch) publishes up to four files at once and
[the other](../stream/direct.patch) offers each file immediately.
Both use [this change](claim.patch). The scanner, single-worker, count
and sorted paths stay fixed. No link-count priority.

Use the [existing process timer](../../../tune/loop.c), strict output
checks, original plan 3, Apple Clang -O3 and fresh processes with
drained pipes. After two warmups, run six alternating pairs per public
task for both versions against production. Choose the larger geometric
mean of the four median paired elapsed ratios. Break exact ties in
favor of batches. Reverify the selected private project with CLean,
require an identical executable, then run the [native tests](../stream/native.py)
and [worker controls](capacity.py).

[Freeze the pair](race.py) before drawing four new seeds from
[2⁶¹, 2⁶²), disjoint from the two earlier votes. Generate 1,536 files
per tree. Run 24 alternating pairs each on wide, nested, flat and
skewed trees. Use the [unchanged checked policy](../../../policy.c)
of at least 1.02× elapsed speedup, 1.00× CPU, 53/96 wins and 0.85×
worst paired median. Veto any regression in a paired or independent
wall median, missing evidence, proof or test failure. No retry on
these holdouts. A positive vote qualifies this pair for an M4 build
after native review. Blood suites and instrumented profiles remain
separate from the decision.

## From open calls to a candidate

The [previous run](../stream/README.md#where-the-time-went) found
5.321 summed milliseconds opening subdirectories under parallel load.
A serial control reduced that to 1.728 ms but also changed the workload.

The new [probe](probe.c) repeats the same 190 directory-relative opens
three times with different background work. It prepares the paths in
memory for this diagnostic alone. For each process, wait until each
peer has completed at least one operation, time the same sequence of
`openat` and `close` calls, then stop the peers. The remote control
forks before creating the threads and runs the timed sequence in the
child. The processes inherit the same paths and open file descriptions
but have separate descriptor tables.

[The driver](probe.py) shuffles the order and discards the warmup round.
The table reports median elapsed time inside `openat` per 190 calls
over 12 fresh processes. Both the [workspace](results/probes/probe.csv)
and [outside-sandbox](results/host/probe.csv) runs used the same binary.
The raw files also include elapsed and thread CPU time for the complete
sequence, including closes, and the background operation counts.

| Background work | Peers | Workspace ms | Outside sandbox ms |
| --- | ---: | ---: | ---: |
| None | 0 | 1.297 | 1.261 |
| Integer arithmetic | 5 | 1.334 | 1.329 |
| Repeated 4 KiB pread | 5 | 3.356 | 2.547 |
| fstatat | 5 | 2.537 | 1.854 |
| Duplicate descriptor and close | 5 | 3.243 | 3.515 |
| Open regular file and close | 1 | 1.853 | 1.784 |
| Same | 2 | 2.210 | 2.135 |
| Same | 3 | 3.598 | 2.666 |
| Same | 4 | 5.869 | 5.341 |
| Same | 5 | 7.701 | 7.548 |
| Five openers in a separate process | 5 | 7.412 | 7.063 |

The large increase persists across processes and outside the sandbox.
Five arithmetic workers have little effect. The probe shows sensitivity
to concurrent I/O even after removing queue contention. It does not
identify a kernel lock, and peers do different amounts of work.

### Public worker-count controls

The [exploratory controls](results/widths/widths.json) vary the worker
limit on the public compiler corpus (`pub fn` and `VM_MAX_BYTES`) and
fixed flat and skewed trees (`pub fn`). All use the same paired process
harness, outputs and tasks as the new screen. These builds passed the
output checks but received no new project receipt. In each group the
four-worker version had the best elapsed ratio.

| Walker | Workers | Elapsed | CPU | Wins |
| --- | ---: | ---: | ---: | ---: |
| [Collect first](results/widths/list3.csv) | 3 | 1.033× | 1.978× | 20/24 |
| [Collect first](results/widths/list4.csv) | 4 | 1.254× | 1.938× | 24/24 |
| [Collect first](results/widths/list5.csv) | 5 | 1.052× | 1.262× | 23/24 |
| [Prior batch](results/widths/batch3.csv) | 3 | 1.191× | 2.182× | 24/24 |
| [Prior batch](results/widths/batch4.csv) | 4 | 1.304× | 1.867× | 24/24 |
| [Prior batch](results/widths/batch5.csv) | 5 | 1.131× | 1.260× | 24/24 |
| [Prior batch](results/widths/batch6.csv) | 6 | 1.060× | 0.987× | 24/24 |

### What CLean checked

The original walker collects the file list before scanning. The
[released change](claim.patch) builds on the [streaming implementation](../stream/batch.patch)
with [immediate publication](../stream/direct.patch). One worker
visits directories depth first. It copies each file's path and leaf
offset into a 64-slot queue if there is space. It scans locally if the
queue is full. Workers take up to four files at a time, with capacity
reserved for idle peers when possible. The root job occupies one worker
until the producer finishes. Publication and retirement synchronize on
the same mutex. Empty queues with active workers cause waiting.

The [public project](results/proof/run.clean) checked 23 units and
modules in [55.186 seconds](results/proof/proof.txt). The original
short-literal and compact NEON obligations remain intact. The
[contract pin](claim.clean) is independent of the candidate C. The
[translated C functions](claim.c) and [Lean theorems](Claim.lean)
establish the following for every 64-bit input.

* `cl_lanes` clamps the online count to 1 through 4. The native caller
  maps a failed signed query to zero before conversion.
* For a nonempty queue of at most 64 and fewer than four active workers,
  `cl_claim` returns between one and four jobs, bounded by the ready
  count. With `r` ready and `a` active it leaves at least
  `min(r - 1, 3 - a)` available. All other inputs return zero.
  Each unsigned subtraction has a preceding guard.
* The existing [slot contract](../stream/Slots.lean) checks admission
  and ring indices. The new loop copies from the original head and
  advances once per claim, including across slot 63.

The [audit](results/proof/Claim/audit.txt) reports only standard Lean
axioms. The verifier also compared original and regenerated C objects.
The [mutation suite](check.sh) rehashes every attempt. An extra worker,
a claim on an empty queue, a missing reservation and admission when all
workers are busy fail the relevant theorem with no receipt.

The native caller must keep counts and offsets valid, protect queue
operations with the mutex, use copied paths and keep parent descriptors
open until after joining. The root worker retains at most 256 such
duplicates and falls back to full paths. Workers stage output privately
until all have succeeded. The [queue model](../workers/WorkQueue.lean)
proves abstract conservation and progress. Connecting that model to
pthreads, memory allocation, descriptor ownership, scheduling, syscalls
and stable files is a native review obligation. The compiler, ABI,
intrinsics and OS remain trusted. No proof covers linked instructions.

The [native tests](results/proof/native.txt) forced three immediate
retirements before five later publications. Waiting eliminated early
retirements. A saturated single worker claimed the root and 64 files,
scanning 239 more locally. The CLI matched rg on nine small tail sizes,
24 ordinary walks and five ThreadSanitizer walks. ASan/UBSan tree checks
and late rejection without partial stdout passed. [Ten CPU-count
controls](results/proof/capacity.json) accounted for each of 449 files
plus the root and compared sorted output including duplicate rows.

## Fresh holdout

Both [public candidates](results/screen.json) won 24/24 pairs. [Immediate
publication](results/eager.csv) achieved 1.340× elapsed and 1.901× CPU
versus [batching](results/burst.csv) at 1.332× and 1.912×. The small
elapsed difference selected immediate publication under the rule fixed
in `b8137e7`. It does not establish which strategy is generally faster.

The verified executable, stress record and production binary were
[frozen](results/holdout/freeze.json) before the [seeds](results/holdout/seeds.json)
were drawn. Each row below represents 24 [new pairs](results/holdout/eager.csv).
Elapsed times are independent medians. Speedups are median paired
ratios (production divided by trial). Larger is better.

| Tree | Query | Production ms | M4 ms | Elapsed | CPU | Wins |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Wide | `pub fn` | 20.420 | 16.114 | 1.240× | 1.699× | 23/24 |
| Nested | `VM_MAX_BYTES` | 28.622 | 21.528 | 1.313× | 1.725× | 24/24 |
| Flat | `Lineage` | 17.634 | 13.683 | 1.274× | 1.928× | 24/24 |
| Skewed | `"pub struct "` | 19.668 | 15.158 | 1.304× | 1.933× | 24/24 |

The [vote](results/holdout/result.json) passed every gate. The geometric
mean of the four paired elapsed ratios was 1.282488×, with 1.240356×
in the slowest case. The CPU ratio of 1.817696× means the trial used
`1 / 1.817696` of production CPU time. These holdouts are spent.

### Verification gap

Use `T_fastest_verified / T_fastest_test_passing - 1` with T defined
as the geometric mean of the four public median times. The same
workloads, flags, native target, timer, strict output checks, warmups,
number of pairs and sinks apply. The [replay](evidence.py) uses no
confirmation rows for this calculation.

* Within the two eligible candidates the gap was **0%**. The fastest
  test-passing time, 16.0658 ms, came from the verified winner.
  The other candidate took 16.1335 ms.
* Across all nine tested builds including the earlier controls, the
  gap was **4.87%**. The unverified [four-worker batch](results/widths/batch4.csv)
  took 15.3196 ms. Its caller has a literal worker cap and the earlier
  queue policy. It did not go through a fresh project proof or holdout.
  The paired baseline varied between the two screens (19.8550 and
  21.4157 ms on these comparisons). The observed absolute gap includes
  host variability. The faster result merits a matched comparison in a
  future screen.

Here verified means that the applicable CLean project passed for that
build. The pthread assumptions above still apply. The SIMD verification
gap is a separate [kernel measurement](../../../../../toolchain/Optimization.md#fused-neon-scan).

## Where the gain came from

These are separate [instrumented builds](profile_io.py) using the same
strict `-n 'pub fn'` compiler workload. Each invocation visited 191
directories and 2,388 files and matched 16,120 sorted rg rows.
After a warmup the profiler shuffled eight rounds per configuration.
Each cell gives the median summed worker time in milliseconds.
Workers overlap, so adding columns does not give process elapsed time.

* Single uses production `-j1`. Production uses six workers.
  List 4 changes only the production worker limit for parallel numbered searches.
* Prior 6 is the [earlier immediate publisher](../stream/direct.patch).
  Prior 4 changes only its worker limit. M4 also uses the checked
  reservation and claim rule.

[Phase measurements](results/profile/phases.csv) separate file handling
(including buffer management), scanning, formatting, queue operations
and condition waits. Retired measures time from each worker finishing
to the last join.

| Walker | Enumerate | File I/O | Scan | Format | Queue | Wait | Retired |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Single | 3.079 | 32.544 | 10.386 | 0.890 | 0 | 0 | 0.001 |
| Production | 3.183 | 97.281 | 12.872 | 1.228 | 0 | 0 | 0.380 |
| List 4 | 3.180 | 51.913 | 10.836 | 0.974 | 0 | 0 | 0.167 |
| Prior 6 | 8.164 | 99.247 | 13.073 | 1.206 | 0.437 | 0.637 | 0.207 |
| Prior 4 | 4.311 | 46.786 | 10.743 | 0.947 | 0.222 | 0.264 | 0.061 |
| M4 | 4.413 | 49.653 | 10.748 | 0.950 | 0.236 | 0.315 | 0.062 |

[Per-call measurements](results/profile/calls.csv) used separate processes
and preserved errno around the probes.

| Walker | Open subdir | fdopendir | readdir | Duplicate fd | closedir | Open file | Read file | Close file |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Single | 1.649 | 1.036 | 0.253 | 0.046 | 0.033 | 22.860 | 9.067 | 0.690 |
| Production | 1.634 | 1.036 | 0.252 | 0.046 | 0.032 | 83.003 | 14.184 | 1.932 |
| List 4 | 1.624 | 1.030 | 0.247 | 0.046 | 0.031 | 38.449 | 10.139 | 1.043 |
| Prior 6 | 5.584 | 1.644 | 0.319 | 0.086 | 0.078 | 83.126 | 14.762 | 2.000 |
| Prior 4 | 2.710 | 1.300 | 0.283 | 0.059 | 0.052 | 37.632 | 11.381 | 1.068 |
| M4 | 2.821 | 1.340 | 0.285 | 0.060 | 0.054 | 37.665 | 10.574 | 1.077 |

Limiting concurrency explains most of the file-open improvement in
both walker designs. The prior four-worker control had almost the
same open cost as the M4 winner. There is no evidence here for a
separate speedup from changing the claim rule. Traversal still costs
more than collecting first. The new implementation can overlap that
work with scanning.

## Direct Blood comparison

The released binary reached 2× on **1/20 process workloads** (1.462×
geometric mean) and **1/12 bbench tasks** (1.374×) against source-built
Blood in the production comparison. The passes were `dense_count` and
`jq_select`. Both exercise unchanged paths. No directory workload
reached 2×. The [separate comparison with the reviewed main port](MAIN.md)
uses the same challenger. Neither suite entered the selection or vote.

The [host](results/host.txt) was a ten-core Apple M4, macOS 26.5.2,
Darwin 25.5.0, arm64 NEON, Apple Clang 21.0.0 and Lean 4.24.0.
The [screen record](results/screen-freeze.json) includes the flags
and source hashes. Before screening the last two idle readings were
94.43% and 93.27%. Confirmation was deferred once, then started with
87.86% and 92.98% idle. This public comparison began with 93.96%
and 94.71% idle. These are aggregate pre-run readings. There was
no affinity or guarantee of sustained quiet.

The [recorded binaries](results/plain/host.txt) include the frozen
pair, identical cjq, source-built bgrep 0.1.9 and bjq 0.1.2 from
[the pinned revision](../../../compiler.sh), rg 16 and jq 1.7.1.
The original harnesses use strict mode, full output checks, fresh
processes, the original worker ceilings and the original output sinks.
The OS page cache may be warm. No preprocessing, indexes, saved file
lists, grouped queries or persistent application caches enter the scores.
The suites overlap and are reported separately.

### Process harness

[Two warmups and 16 balanced rounds](results/plain/samples.csv) used
drained pipes. The trial beat production on 15/16 `compiler` searches
for `pub fn` and 16/16 `rare` searches for `VM_MAX_BYTES`. Their median
CPU times fell from 129.245 to 68.905 ms and from 129.744 to 68.904 ms.
Ratios use the unrounded elapsed medians.

| Process workload | Production ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.835 | 12.263 | 24.036 | 1.960× |
| `dev_names` | 12.123 | 12.072 | 10.488 | 0.869× |
| `arch_count` | 11.781 | 12.235 | 10.784 | 0.881× |
| `lib_count` | 8.100 | 8.388 | 13.736 | 1.638× |
| `edge_lines` | 16.248 | 16.259 | 24.456 | 1.504× |
| `dense_count` | 16.442 | 16.664 | 77.928 | 4.676× |
| `error_count` | 6.050 | 5.934 | 7.044 | 1.187× |
| `big_packages` | 8.674 | 8.803 | 10.914 | 1.240× |
| `package_fields` | 10.137 | 9.839 | 13.714 | 1.394× |
| `sections` | 9.205 | 8.977 | 12.073 | 1.345× |
| `slow_nodes` | 10.364 | 10.598 | 12.986 | 1.225× |
| `sensor_fields` | 11.411 | 11.547 | 15.581 | 1.349× |
| `log_regex` | 13.759 | 13.814 | 16.369 | 1.185× |
| `array_filter` | 9.702 | 9.726 | 17.613 | 1.811× |
| `log_count` | 12.512 | 12.599 | 15.299 | 1.214× |
| `json_levels` | 9.721 | 9.591 | 18.201 | 1.898× |
| `json_select` | 9.788 | 9.818 | 19.544 | 1.991× |
| `tiny_files` | 88.528 | 89.062 | 104.875 | 1.178× |
| `compiler` | 27.482 | 20.143 | 29.534 | 1.466× |
| `rare` | 26.836 | 19.852 | 29.406 | 1.481× |

### bbench

The [original suite](results/plain/bbench/samples.jsonl) used three
warmups and ten samples per program in ABBA order. The last three
columns are from a [separate four-program comparison](results/with-main/samples.jsonl)
that added production. Only the original suite counts toward the score.
Here `compiler` uses one worker. The parallel numbered searches are
`code`, `name` and `rare`.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control production ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.098 | 14.680 | 1.121× | 12.713 | 12.660 | 15.161 |
| `jq_array` | pipe | 9.014 | 16.697 | 1.852× | 8.874 | 9.175 | 16.753 |
| `jq_levels` | pipe | 9.428 | 17.949 | 1.904× | 9.145 | 9.244 | 17.295 |
| `jq_select` | pipe | 9.184 | 18.637 | 2.029× | 9.017 | 9.221 | 18.655 |
| `regex_count` | null | 11.733 | 15.525 | 1.323× | 11.881 | 11.883 | 15.150 |
| `error_latency` | null | 9.629 | 9.742 | 1.012× | 9.648 | 9.751 | 9.555 |
| `literal` | pipe | 5.809 | 6.922 | 1.192× | 5.523 | 5.436 | 7.108 |
| `tree` | null | 89.241 | 104.242 | 1.168× | 86.875 | 88.576 | 104.241 |
| `compiler` | pipe | 50.822 | 47.277 | 0.930× | 50.188 | 50.037 | 46.232 |
| `code` | null | 19.092 | 28.262 | 1.480× | 26.101 | 18.949 | 28.383 |
| `name` | null | 18.694 | 27.956 | 1.495× | 25.951 | 18.675 | 28.312 |
| `rare` | null | 19.648 | 28.902 | 1.471× | 26.172 | 18.644 | 28.760 |

## Replay and new experiments

The [evidence checker](evidence.py) reconstructs both patched headers,
recipes and ledgers from the frozen inputs. It checks the compiler-tree
identity, regenerates synthetic data hashes, runs the original C judge
on raw paired rows and applies the additional per-task veto.
[Ten tests](test_evidence.py) exercise substitutions, altered timings,
invalid worker counts, seed reuse and separation of search and
confirmation data. In particular, doubling the CPU times and issuing a
new manifest still fails promotion. The [installation tests](test_install.py)
alter private copies, issue new local receipts and require rejection
of a rehashed candidate, a substituted executable and a replaced log.
They also check that an unrelated link is left alone.

The archive is [pinned in the checkout](approved.sha256). The reviewed
checkout, archive pin, scripts, compiler and Lean environment are trusted.
Anyone who can replace the complete reviewed checkout can replace the
decision. The release check detects stale local inputs and binaries
when run. The CLI itself does no verification.

From the repository root after `make`, run the following to check the
vote offline or rebuild the private finalist without installing it.

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make -C examples/blood replay-overlap
make -C examples/blood reproduce-overlap
```

To compare all eight sorted outputs independently, fetch the pinned
corpus with curl and tar. From `examples/blood` after the offline replay,
run

```sh
sh compiler.sh
python3 lab/apple/overlap/evidence.py --corpus
```

For a new experiment use a quiet M4 with the recorded toolchain.
From `examples/blood`, after building CLean, run these commands in a
fresh checkout. Keep the tests, profiling and public controls separate
from confirmation. The optional probes and width controls use new
directories each time. Confirmation refuses an existing holdout.

```sh
set -eu
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make check build/tune-replay
sh compiler.sh
s=lab/apple/overlap
d=$(mktemp -d build/experiment.XXXXXXXX)
python3 "$s/probe.py" --collect "$d/probes"
python3 "$s/widths.py" "$d/widths"
python3 "$s/race.py" screen >"$d/screen.log"
job=$(head -1 "$d/screen.log")
winner=$(jq -r .selected "$job/screen.json")
python3 "$s/race.py" verify "$job"
python3 "$s/race.py" confirm "$job"
python3 "$s/profile_io.py" "$job"
```

For the two optional public suites, follow the [pinned SDK steps](../README.md#reproduction)
through `make upstream`. Keep the same shell and directory. The second
comparison requires `c024b2c` in Git history. Each result goes into a
fresh `build/compare-adaptive.*` directory.

```sh
make target-tools
sh adaptive/blood.sh "$job/holdout/$winner" "$job/holdout/stock"
make baseline
sh adaptive/blood.sh "$job/holdout/$winner" build/before/cgrep
```
