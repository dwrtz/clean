# Streaming file jobs on Apple Silicon

**KEEP the production walker.** On 2026-12-30 the challenger won 81 of
96 fresh pairs. Its 1.039× elapsed speedup cost 4.57% more CPU. It
failed the CPU requirement. Opening subdirectories took the largest
share of the additional enumeration time, even with just one worker
traversing the tree.

See [the replay commands](#replay), [per-workload comparisons with
production](#direct-blood-comparison) and [the reviewed main port](MAIN.md).
The [earlier shared queue](../workers/README.md) and [historical Linux
results](../README.md#historical-observations) have separate measurements.

## Protocol before the new screen

Start from Apple production `b4baefc`. Preserve the six-worker limit and
the single-worker, sorted and count paths. Run one depth-first producer
and publish only file jobs, retaining a bounded set of parent descriptors.
Compare [batches of four](batch.patch) with [immediate publication](direct.patch).
Both use [the same C queue arithmetic](slots.c). The prior [shared
directory queue](../workers/README.md) is an additional control. It
already lost its own vote and is ineligible for this one.

Use the [same timer](../../../tune/loop.c) and [workload definitions](../workers/trees.py).
Start a new process in strict mode each time. Drain the pipe and check
every output against sorted rg lines including duplicates. After two
warmups, screen each variant against production over six alternating
pairs per public workload. Select the new implementation with the
largest geometric mean of four median paired elapsed ratios.

Pass the full CLean project and the native stress tests. Require
identical screen and proof builds. Freeze that pair once, then draw
fresh seeds from [2⁶², 2⁶³), disjoint from the previous experiment.
Generate four 1,536-file trees. Keep the [same promotion rule](../../../policy.c)
and individual regression veto. Require at least 1.02× elapsed, 1.00×
CPU, 53/96 wins and 0.85× worst paired median. Also require every
individual paired and independent wall median to hold or improve.
A failed test, incomplete evidence or failed proof keeps production.
A positive vote requires native review before installation. Public
Blood comparisons and phase measurements have no vote.

## How the trial works

The [trial driver](trial.py) applies patches to private copies of the
verified production source. Only the unsorted parallel numbered path
changes. The worker that claims the root visits directories depth first
and publishes files in a 64-slot ring. It copies each path and the
offset of its leaf name. It retains at most 256 duplicate parent
descriptors until the workers join. If no descriptor is available, the
job carries the full path. A full queue sends work back to the producer
for local scanning. No worker waits for space.

The challenger stages four files per publication and flushes a final
partial batch. The other version offers each file immediately. Both take
up to four jobs at a time. An empty queue with active workers causes
waiters to sleep until a publication or the last completion. Neither
version prioritizes directories by link count. The [previous
experiment](../workers/README.md#where-workers-stop) tested that switch
separately.

### Proof and tests

The [pinned Lean contract](Slots.lean) applies to the translation of
[the actual C functions](slots.c) the private walker calls. For all
64-bit inputs, `cl_room` accepts exactly 1 to 4 additional jobs with
a resulting count at most 64. The subtraction is guarded. For two
coordinates below 64, `cl_slot` computes their sum modulo 64. Invalid
coordinates return 64 before addition. Valid sums are at most 126.
[Two mutations](check.sh) regenerate the manifests, admit a 65th job
or wrap by 63, and must fail at the corresponding theorem without
issuing a receipt.

The [project](results/proof/run.clean) took 52.343 seconds to
[verify](results/proof/proof.txt) across [22 units and modules](results/proof/receipt.txt).
The verifier compared original and
generated objects for the checked C units. The [new theorem audit](results/proof/slots-audit.txt)
uses `propext` and `Quot.sound`. The screen, verified rebuild and frozen
trial used the [same executable](results/holdout/freeze.json). There is
no proof execution or instrumentation in the timed path.

[WorkQueue.lean](../workers/WorkQueue.lean) models an abstract queue.
The connection from that model to pthreads, the ring callers' invariants,
descriptor ownership, progress, native file handling and the stable
tree assumption still require review. The compiler, ABI, intrinsics and
OS are trusted. There is no linked instruction proof. The verified
short-literal line counter is unchanged. These scheduling results do
not measure a new verification gap for the SIMD kernels.

[Native tests](native.py) forced an empty queue while the root worker
could publish. Immediate retirement lost five workers before two later
publications. The waiting version retired none early. With one worker and
a saturated ring, the test observed 65 claims including the root and 60
local overflow batches. All remaining counts were zero. The
[stress record](results/proof/stress.json) includes nine tail sizes,
24 ordinary walks and five ThreadSanitizer walks on a 303-file tree with
over 256 nonempty directories. CLI and tree tests, ASan/UBSan tree checks
and rejection without partial output on a late invalid file also passed.

## Selection and confirmation

The [eleven unverified prototypes](results/exploration/inventory.json)
predate the [protocol and candidates](trial.py) frozen at `fde1e28`.
They varied descriptor retention, path lookup, publication, read buffer
sizes, ARM reductions and Darwin bulk enumeration. The three
`getattrlistbulk` versions scored 0.941× to 0.960× on public inputs.
An earlier size parser assumed every entry had file data length.
Directory records omitted it and the strict command exited 2. The
corrected versions check the returned attributes. These preliminary
tests had no vote. The original `bulk` binary was overwritten before
hashing. Its patch and timings survive. The [native rebuild](pilot.py)
prints a reconstruction hash for it and compares the other ten
executables against their recorded hashes.

The [screen](results/screen.json) used the compiler corpus with
`pub fn` and `VM_MAX_BYTES` and fixed flat and skewed trees with
`pub fn`. Ratios are production divided by trial. Larger is better.

| Implementation | Elapsed | CPU | Worst elapsed | Wins |
| --- | ---: | ---: | ---: | ---: |
| [Immediate](results/direct.csv) | 1.050× | 0.972× | 1.010× | 20/24 |
| [Batch](results/batch.csv) | 1.055× | 0.973× | 1.024× | 20/24 |
| [Prior shared queue, control only](results/shared.csv) | 1.071× | 0.990× | 1.027× | 22/24 |

The batch version advanced. The [four seeds](results/holdout/seeds.json)
were drawn after the [freeze](results/holdout/freeze.json). Each row
below uses 24 [fresh paired runs](results/holdout/batch.csv). Times are
independent medians. Speedups are medians of paired ratios. The
[decision](results/holdout/result.json) uses their geometric means.

| Tree | Query | Production ms | Trial ms | Elapsed | CPU | Wins |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Wide | `pub fn` | 18.784 | 17.842 | 1.046× | 0.957× | 21/24 |
| Nested | `VM_MAX_BYTES` | 25.639 | 24.410 | 1.051× | 0.895× | 23/24 |
| Flat | `Lineage` | 16.718 | 16.244 | 1.024× | 0.993× | 17/24 |
| Skewed | `"pub struct "` | 18.452 | 17.787 | 1.037× | 0.984× | 20/24 |

Every elapsed median improved. Every CPU median ratio fell below
one. The aggregate CPU ratio was 0.956325, so the trial used
`1 / 0.956325 - 1` more CPU, about 4.57%. The CPU veto kept
production in place. These holdouts are spent.

## Where the time went

The [previous profile](../workers/README.md) showed enumeration rising
from 2.876 to 9.220 summed worker milliseconds. I repeated it with the
production, shared and new batch walkers and a production `-j1` control.
Each strict `-n 'pub fn'` call opened 2,388 files and matched all 16,120
sorted output rows from rg. The parallel runs used six workers.

These are [phase medians](results/phases.csv) over eight instrumented
runs per row. They sum each phase across workers. Overlap means these
times cannot be added to estimate end-to-end latency. The [two clocks](phases_cpu.py)
ran in separate processes. Reading the thread CPU clock adds overhead,
especially to frequent operations. Compare walkers within each clock.

| Clock, ms | Walker | Enumerate | File I/O | Scan | Format | Queue | Wait | Retired |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Wall | Single | 3.433 | 36.263 | 10.328 | 0.942 | 0 | 0 | 0.001 |
| Wall | Production | 3.364 | 102.120 | 13.259 | 1.325 | 0 | 0 | 0.370 |
| Wall | Shared | 9.566 | 99.939 | 13.214 | 1.360 | 0.401 | 0.373 | 0.218 |
| Wall | Batch | 9.368 | 102.915 | 13.296 | 1.379 | 0.327 | 0.708 | 0.238 |
| CPU | Single | 3.310 | 37.171 | 11.919 | 2.125 | 0 | 0 | — |
| CPU | Production | 3.252 | 98.218 | 15.157 | 2.897 | 0 | 0 | — |
| CPU | Shared | 9.382 | 94.449 | 15.085 | 2.853 | 0.616 | 0.072 | — |
| CPU | Batch | 9.343 | 97.300 | 14.876 | 2.831 | 0.578 | 0.085 | — |

Enumeration includes opening directories. File I/O includes closing and
buffer handling. Format includes staging output. Queue covers job
transfer and synchronization, wait covers the condition variable, and
retired measures elapsed time from each worker finishing to the last
join. Cross-thread retirement times require the wall clock.

A [separate trace](calls.py) used [per-call timers](calls.h) in another
eight runs per row. The serial control keeps the batch algorithm and
forces one worker. All four versions opened 190 subdirectories and
created 191 directory streams. The [raw counts and times](results/calls.csv)
are independent of the promotion vote.

| Walker | Open subdir | fdopendir | readdir | Duplicate fd | closedir | Open file | read | Close file |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Production | 1.608 | 1.073 | 0.256 | 0.045 | 0.032 | 81.764 | 16.616 | 1.934 |
| Shared | 6.030 | 2.462 | 0.545 | 0 | 0.181 | 80.888 | 15.420 | 1.947 |
| Batch | 5.321 | 1.797 | 0.333 | 0.088 | 0.074 | 82.169 | 15.627 | 1.945 |
| Serial batch | 1.728 | 1.241 | 0.287 | 0.044 | 0.045 | 23.270 | 10.306 | 0.710 |

The batch walker spent 3.713 additional summed elapsed milliseconds in
subdirectory opens compared with production. The difference in
`readdir` was only 0.077 ms. Forcing the same traversal to one worker
brought subdirectory opens back near production. The serial control also
changes scheduling and file access. These measurements suggest testing
how concurrent file and directory opens interact. They cannot identify
a specific kernel lock or prove the cause of the CPU increase.

## Direct Blood comparison

The trial reached 2× against source-built Blood on **1/20 process
workloads** (1.425× geometric mean) and **0/12 bbench tasks** (1.257×).
Only `dense_count` passed. Its scanner was unchanged. The suites overlap.
No directory workload reached 2×. These public measurements have no vote.

The [host](results/host.txt) was a ten-core M4 running macOS 26.5.2,
Darwin 25.5.0 arm64 NEON, Apple Clang 21.0.0 and Lean 4.24.0. We used
[plan 3 at -O3](results/screen-freeze.json) with no CPU affinity. The
[executables](results/plain/host.txt) include the frozen pair, an
identical cjq, source-built bgrep 0.1.9 and bjq 0.1.2 from
[the pinned revision](../../../compiler.sh), rg 16 and jq 1.7.1.

The host was intermittently busy. Idle readings before screening were
86–87%. After two deferrals they were 82% before confirmation and
85–86% before this comparison. These aggregate samples cannot establish
a quiet run. For example, Blood's `rare` calls ranged from 28.332 to
51.184 ms. The [main port comparison](MAIN.md) is a separate run on the
same machine. Do not pool these samples or infer a code change from
differences in unaffected tasks.

Both harnesses start fresh processes with strict mode, full output
parity checks, original worker limits and original sinks. The OS page
cache can be warm. No indexes, saved file lists, grouped queries,
preprocessing or persistent application caches enter these results.

### Process harness

The [raw timings](results/plain/samples.csv) follow two warmups and
use 16 balanced rounds with drained pipes. The batch trial beat
production on 16/16 `compiler` searches for `pub fn` and 12/16 `rare`
searches for `VM_MAX_BYTES`. Median `compiler` CPU rose from 143.268 to
149.265 ms. Ratios use unrounded elapsed medians.

| Process workload | Production ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 13.847 | 13.584 | 26.048 | 1.918× |
| `dev_names` | 13.478 | 13.938 | 13.339 | 0.957× |
| `arch_count` | 14.038 | 13.976 | 13.232 | 0.947× |
| `lib_count` | 10.723 | 12.006 | 16.389 | 1.365× |
| `edge_lines` | 17.607 | 17.575 | 25.887 | 1.473× |
| `dense_count` | 17.394 | 17.377 | 80.322 | 4.622× |
| `error_count` | 7.549 | 6.988 | 8.418 | 1.205× |
| `big_packages` | 9.417 | 9.358 | 11.658 | 1.246× |
| `package_fields` | 10.626 | 10.652 | 15.144 | 1.422× |
| `sections` | 9.695 | 9.657 | 12.300 | 1.274× |
| `slow_nodes` | 10.959 | 10.831 | 13.230 | 1.221× |
| `sensor_fields` | 12.147 | 12.099 | 15.881 | 1.313× |
| `log_regex` | 14.931 | 14.921 | 17.569 | 1.177× |
| `array_filter` | 9.567 | 9.973 | 17.671 | 1.772× |
| `log_count` | 13.125 | 13.092 | 16.807 | 1.284× |
| `json_levels` | 9.956 | 10.184 | 19.303 | 1.895× |
| `json_select` | 10.664 | 10.972 | 20.350 | 1.855× |
| `tiny_files` | 130.895 | 103.065 | 157.595 | 1.529× |
| `compiler` | 31.845 | 29.563 | 29.879 | 1.011× |
| `rare` | 39.443 | 31.130 | 36.224 | 1.164× |

### bbench

The [original bbench run](results/plain/bbench/samples.jsonl) uses three
warmups, ABBA order and ten samples per program. The last three columns
are from a [separate four-program control](results/with-main/samples.jsonl)
that adds production. Only the original run counts toward the bbench score.
The `compiler` task here runs single-worker. The parallel numbered path
is used by `code`, `name` and `rare`.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control production ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 14.615 | 17.783 | 1.217× | 13.006 | 13.092 | 15.441 |
| `jq_array` | pipe | 9.758 | 17.989 | 1.843× | 9.282 | 9.426 | 17.637 |
| `jq_levels` | pipe | 9.786 | 18.583 | 1.899× | 9.494 | 9.524 | 18.754 |
| `jq_select` | pipe | 9.868 | 19.534 | 1.980× | 9.928 | 9.643 | 19.990 |
| `regex_count` | null | 12.853 | 16.667 | 1.297× | 12.376 | 12.391 | 16.020 |
| `error_latency` | null | 11.255 | 10.950 | 0.973× | 10.624 | 10.468 | 10.805 |
| `literal` | pipe | 7.513 | 8.703 | 1.158× | 6.942 | 7.263 | 8.480 |
| `tree` | null | 96.271 | 100.624 | 1.045× | 94.974 | 95.231 | 100.299 |
| `compiler` | pipe | 60.929 | 56.329 | 0.924× | 54.627 | 55.089 | 50.563 |
| `code` | null | 26.876 | 29.311 | 1.091× | 28.362 | 25.399 | 27.285 |
| `name` | null | 27.658 | 29.868 | 1.080× | 27.308 | 25.777 | 27.759 |
| `rare` | null | 26.856 | 29.773 | 1.109× | 27.775 | 25.619 | 28.749 |

## Replay

On Apple Silicon use Apple Clang, Lean 4.24.0, Make, Python 3, patch,
sha256sum, awk, rg and jq. From a fresh checkout at the repository root
run the following commands.

```sh
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
make stream-check
make -C examples/blood replay-stream
make -C examples/blood reproduce-stream
```

`stream-check` rechecks the arithmetic and the two mutations.
`replay-stream` also works without a Lean build, Blood installation,
compiler corpus or new timings. It checks [the archive](results/manifest.sha256),
reconstructs candidate sources and recipes, regenerates synthetic
input hashes, checks the proof record, rescores the original samples
and prints both Blood comparisons. It runs [eight negative tests](test_review.py)
including a substituted binary, altered proof, reused seed range and
rewritten decision.

`reproduce-stream` additionally requires the recorded compiler and target
to match native hashes. It rebuilds the exploratory variants, reruns the
public verifier on the selected project and repeats the native stress
and sanitizer suite in a private directory. It leaves production in
place. A clean Git export of `3ba9dd9` reproduced both executable hashes,
the proof snapshot and the normalized proof log. Verification took
95.077 seconds during the concurrent isolated suite. The stress tests,
sanitizers and early retirement control all passed again.

For an independent check of all eight sorted rg oracles, run
the following from `examples/blood` after `make replay-stream`. Fetching
the pinned compiler corpus needs curl and tar.

```sh
sh compiler.sh
python3 lab/apple/stream/review.py --corpus
```

## New measurements

Use a quiet M4 matching the recorded toolchain. From `examples/blood`
after building CLean as above, run the following commands. The
confirmation directory is created once per job. Stop on any error.
Allow builds and other tests to finish before timing.

```sh
set -eu
make check build/tune-replay
sh compiler.sh
s=lab/apple/stream
log=$(mktemp build/stream-screen.XXXXXXXX)
python3 "$s/trial.py" screen >"$log"
job=$(head -1 "$log")
winner=$(jq -r .selected "$job/screen.json")
python3 "$s/trial.py" verify "$job"
python3 "$s/trial.py" confirm "$job"
python3 "$s/phases_cpu.py" "$job"
python3 "$s/calls.py" "$job"
```

To repeat the public Blood comparisons, follow the [pinned SDK
instructions](../README.md#reproduction) through `make upstream`.
Keep the same shell and working directory. The second invocation
requires `c024b2c` in Git history. Each creates a separate
`build/compare-adaptive.*` directory.

```sh
make target-tools
sh adaptive/blood.sh "$job/holdout/$winner" "$job/holdout/stock"
make baseline
sh adaptive/blood.sh "$job/holdout/$winner" build/before/cgrep
```
