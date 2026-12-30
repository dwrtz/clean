# Direct search on Apple Silicon

See the [shipping Apple CLI](compact/README.md), the
[single-lane trial](layout/README.md), the
[parallel directory experiment](workers/README.md), the
[streaming follow-up](stream/README.md), the
[promoted M4 walker](overlap/README.md) and the
[matched scheduler comparison](handoff/README.md) for later comparisons.
The tables below retain the first run for comparison.

The goal remains at least **2× against source-built Blood on every workload**.
The M4 run reached it on **1/20** process workloads (geometric mean 1.368×)
and **0/12** bbench tasks (1.197×). The suites overlap. The comparison
uses single queries on live inputs, fresh processes and warm OS file caches.
It excludes indexes, preprocessing, saved file lists, cache-assisted searches
and grouping. The only pass was `dense_count`. The unrounded ratio for
`dependencies` was 1.997601×, below the cutoff.

The [verified counter](../../ShortProof.lean) reduced `lib_count` from
11.645 to 9.400 ms and won all 16 paired comparisons against the port
of main. That is 1.453× relative to Blood. The pattern `ERROR` has five
bytes and bypasses this counter. The `pub fn` directory tasks also use a
different scanner. The [independent optimizer holdout](../../../../toolchain/Optimization.md)
kept the lane-reduction kernel. **No scheduler or further kernel rewrite
was promoted.**

## Starting point and host

- Started from fetched `main` at `c024b2c1791406b258f1dffff4f79542be2b871e`.
  The separate experimental branch had advanced from the reviewed
  `f03062d` to `c5a76300f6009f719736eabec318c010cb003ea6`. It was left separate.
- Apple M4, 10 logical CPUs, arm64 NEON, Darwin 25.5.0, Apple Clang
  21.0.0 (clang-2100.1.1.101), Lean 4.24.0. No native AVX. The baseline
  Linux bootstrap needed procfs and FTLC was absent. The original x86
  wrappers and PGO recipes were not runnable natively.
- [The main port](baseline.py) reads cgrep from that commit, preserves
  its original mask loops, prefetch and suffix and uses the same Darwin
  libc, NEON and directory adapters as this branch. Both use plan 3 at
  `-std=c17 -O3 -D_DARWIN_C_SOURCE -Wall -Wextra -Werror -pthread`.
  Cjq plan 6 is byte-identical in both arms and omits `-pthread`.
  The table calls the new binary “verified” to identify the build with
  the source-verified kernel. Its entire CLI is outside that proof.
- Blood 0.0.25 built bgrep 0.1.9, bjq 0.1.2 and bbench 0.1.0 from
  `be7b171416f1bac87becd98a04b8500d7f0d89c7` with `--release`.
  Native references were ripgrep 16.0.0 and jq 1.7.1-apple.
  See [host, load and executable hashes](plain/host.txt).
- CPU idle was 88.79% in the last preflight sample. This was a live
  workstation, with no enforced quiet-host cutoff or Linux affinity.
  The one-minute load was 6.15 at process-suite start and 5.04 at finish.
  Treat the results as local observations. Bbench flagged the missing
  load gate and pinning. No simultaneous Lean jobs ran during the suites.

## Fresh wall-time medians

The [process harness](plain/samples.csv) uses two warmups then 16
balanced rounds. All four tools write to a drained pipe. It times from
fork through exit and checks every output against rg or jq, sorting
directory lines only after timing. The [original bbench suite](plain/bbench/samples.jsonl)
uses three warmups, ten samples per tool, ABBA ordering, an epoch lock
and the original pipe or null destination. Both suites require
`--strict-fast` for CLean, preserve single-worker arguments and the
six-worker cgrep cap, and disable Blood's cache. Bbench checks the
[pinned output digests](../../outputs.sha256).

A [second bbench run](with-main/samples.jsonl) added main as a fourth
arm so main, this branch, Blood and the reference ran together. Its
control columns are separate from the three-way score. Values are
milliseconds, with unrounded Blood and CLean medians used for the ratios.

| Process workload | Main port ms | Verified ms | Blood ms | Blood / verified |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.693 | 11.675 | 23.322 | 1.998× |
| `dev_names` | 11.612 | 11.565 | 9.374 | 0.811× |
| `arch_count` | 10.943 | 10.949 | 9.855 | 0.900× |
| `lib_count` | 11.645 | 9.400 | 13.659 | 1.453× |
| `edge_lines` | 15.735 | 15.759 | 23.365 | 1.483× |
| `dense_count` | 15.704 | 15.702 | 76.999 | 4.904× |
| `error_count` | 8.314 | 8.411 | 6.238 | 0.742× |
| `big_packages` | 8.453 | 8.294 | 10.163 | 1.225× |
| `package_fields` | 9.082 | 9.318 | 12.945 | 1.389× |
| `sections` | 8.294 | 8.305 | 10.651 | 1.283× |
| `slow_nodes` | 9.933 | 10.019 | 12.096 | 1.207× |
| `sensor_fields` | 10.928 | 10.978 | 15.152 | 1.380× |
| `log_regex` | 13.022 | 13.443 | 15.085 | 1.122× |
| `array_filter` | 9.222 | 9.165 | 17.220 | 1.879× |
| `log_count` | 12.505 | 12.535 | 16.131 | 1.287× |
| `json_levels` | 9.327 | 9.396 | 18.070 | 1.923× |
| `json_select` | 9.681 | 9.568 | 18.944 | 1.980× |
| `tiny_files` | 78.037 | 78.417 | 87.833 | 1.120× |
| `compiler` | 24.920 | 24.931 | 25.963 | 1.041× |
| `rare` | 24.117 | 24.011 | 25.424 | 1.059× |

| bbench task | Sink | Verified ms | Blood ms | Blood / verified | Control main ms | Control verified ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.628 | 15.187 | 1.203× | 12.092 | 11.921 | 14.015 |
| `jq_array` | pipe | 9.066 | 16.347 | 1.803× | 8.716 | 9.012 | 16.371 |
| `jq_levels` | pipe | 9.397 | 17.732 | 1.887× | 8.979 | 9.004 | 17.037 |
| `jq_select` | pipe | 9.280 | 18.292 | 1.971× | 9.002 | 9.223 | 18.612 |
| `regex_count` | null | 11.387 | 14.672 | 1.288× | 11.280 | 11.106 | 14.599 |
| `error_latency` | null | 9.392 | 9.327 | 0.993× | 9.107 | 9.373 | 9.148 |
| `literal` | pipe | 9.198 | 7.207 | 0.783× | 9.427 | 9.741 | 7.201 |
| `tree` | null | 78.434 | 85.130 | 1.085× | 76.065 | 77.548 | 86.517 |
| `compiler` | pipe | 47.466 | 43.667 | 0.920× | 46.742 | 47.207 | 42.623 |
| `code` | null | 23.877 | 24.523 | 1.027× | 23.665 | 23.756 | 24.336 |
| `name` | null | 23.506 | 23.880 | 1.016× | 23.467 | 23.752 | 24.623 |
| `rare` | null | 24.125 | 24.700 | 1.024× | 23.323 | 23.526 | 24.192 |

## Directory scheduling experiment

The stock numbered walker collects all files before the workers start.
It cannot publish work late. The [lab queue](scheduler.h) lets an active
worker publish subdirectories. It compares immediate retirement with
waiting until the queue is empty **and** all producers have finished.
A separate switch sorts root jobs by descending link count. No source
from the experiment is linked into the shipped tool.

The [profile](profile.py) runs strict numbered `pub fn` searches on
2,388 files in the pinned compiler corpus with a drained pipe. Each
case gets one discarded warmup, 14 fresh-process timings and four
separately instrumented trials, with shuffled order. All outputs matched
rg after sorting, retaining duplicates. [Raw data](samples.csv) includes
the numbers of early retirements and subsequent publications.

| Walker | Workers | Elapsed ms | Enumerate | Open/read | Scan | Format | Queue wait | Retired |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Single | 1 | 47.914 | 3.126 | 31.404 | 10.400 | 0.933 | 0 | 0.001 |
| Stock | 6 | 25.469 | 3.126 | 96.317 | 12.734 | 1.221 | 0 | 0.370 |
| Retire | 6 | 23.285 | 9.784 | 94.964 | 12.349 | 1.246 | 0 | 0.814 |
| Wait | 6 | 23.283 | 10.089 | 95.532 | 12.934 | 1.364 | 0.773 | 0.190 |
| Retire + links | 6 | 23.149 | 9.750 | 96.914 | 13.236 | 1.322 | 0 | 0.493 |
| Wait + links | 6 | 23.489 | 9.671 | 94.204 | 12.797 | 1.203 | 0.509 | 0.180 |

The elapsed column uses runs with phase timers disabled. Phase columns are medians
of sums of exclusive wall milliseconds across threads in diagnostic
processes. They overlap across threads. Open/read includes close and
buffer management. Format includes emission to the per-worker buffer.
Final writes, process startup and joining are included in elapsed.
Queue wait measures the condition variable. Retired measures time from
each worker finishing until the last join.

Five workers retired with active peers in every unprioritized retirement
trial. In one trial a directory was published afterwards. Waiting
prevented this in all trials. A separate forced-interleaving test blocks
the sole initial producer until another worker finds the empty queue,
then checks for a late publication and exact output with and without
link ordering. In the natural workload waiting saved only 0.002 ms
without ordering and cost 0.340 ms with it. File I/O dominated. Keep
the production traversal until fresh directory holdouts justify a change.

## Historical observations

[Archived Linux one-off runs](../target/README.md) scored 13/20 and
5/12 on main. The reviewed experimental run scored 14/20 and 6/12,
with 41/96 wins and KEEP on its directory holdout. The reported VM
contention exceeded half the pinned CPU's time in those experimental
suites. None of these numbers contributes to the Apple score.

## Reproduction

From the repository root with Xcode command line tools, Lean 4.24.0,
Make, Python 3, rg, jq, sha256sum, curl, xz and tar, run

```sh
export LEAN="$(elan which lean)"
make
make short-check
make -C examples/blood check sanitize
make -C examples/blood replay-apple
cd examples/blood
sh compiler.sh
python3 lab/apple/profile.py --test
python3 lab/apple/profile.py
```

To rerun the source comparison, use a checkout with the starting commit
in its Git history. The following installs the pinned compiler only in
the ignored build directory. The second bbench run is optional.

```sh
mkdir -p build/blood-sdk build/downloads
file=blood-0.0.25-macos-arm64.tar.gz
curl -fLsS "https://github.com/anomalyco/blood/releases/download/v0.0.25/$file" -o "build/downloads/$file"
echo "d480f13c805a11a829297fd5dcc9cb0cef71fbcbbacae87725dd3edaabdbe566  build/downloads/$file" | sha256sum -c - &&
  tar xzf "build/downloads/$file" -C build/blood-sdk
BLOOD=build/blood-sdk/blood make upstream
make compare-plain
BBENCH=build/upstream/bbench sh bench.sh --with-main
```

Fresh records stay in `build/plain` and `build/results/with-main`.
Use `make require-target RESULTS=build/plain` to fail on any missed
threshold. The Linux inotify index tests, native x86 execution and
ELF instruction checks were excluded from these arm64 runs.
