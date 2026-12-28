# Automatic tuning for cgrep and cjq

Run these commands from `examples/blood` after [building CLean](../../../README.md#quick-start). The search uses GCC on x86-64-v3 Linux, Lean, FTLC, GNU Make, coreutils, awk, ripgrep and jq. The inputs are generated locally. A full search includes ASan and UBSan builds.

```sh
make tune                   # compare against the checkout's default builds
make tune TUNE_BASE=previous # repeat the second search vs 6b00b58
make tune TUNE_BASE=previous TUNE_SET=initial # rerun the original candidate family
make replay-tune            # score the archived experiment without Lean or new timings
make test-tune              # replay, check the thresholds and run negative controls
```

Set `PIN_CPU` to an allowed CPU if 2 is unavailable. The historical run needs [6b00b58](https://github.com/dwrtz/clean/commit/6b00b58f8450c5307ba2a7cd4c36b9b0fb458292) in local Git history. To use the same versions of ripgrep and jq, first run `make rivals` and prepend `$PWD/build/bin` to PATH and `$PWD/build/lib` to LD_LIBRARY_PATH. Here we set `ASAN_OPTIONS=detect_leaks=0` because LeakSanitizer could not trace processes in the sandbox.

On success, `build/tuned/cgrep` and `build/tuned/cjq` point to the selected pair. Each tool independently keeps the incumbent when its challenger falls short. The symlink changes only after both decisions. A failed run leaves the prior installation intact. Each run has a fresh directory under `build/loop.*`, including the executables, reference output and a results directory. To audit a local run, use `make build/tune-replay && sh tune/replay.sh build/tuned/../results`. The search never rewrites tracked files. Run one search at a time in a checkout. [defaults](defaults) specifies the recipes used by ordinary builds.

## Agent-directed changes

An agent can also change the implementation itself and check the result against saved binaries. See the [directory search experiment](../lab/trees/README.md) for the later cgrep changes and the `make check-tree` command. It applies the same promotion rule to four recursive queries. The original two searches below were run before that change, at [bff546c](https://github.com/dwrtz/clean/commit/bff546cc6798f206e3bce5b2a31d96b59ee6d306).

## Two search runs

Both started from the exact binaries of the previous release, rebuilt on a shared Linux Xeon Platinum 8370C with GCC 14.2.0. These are complete CLI measurements on warm file data. A 1.174× speedup means about 14.8% less time for the same work.

| Search | Finalist | Training wall | Validation wall | Validation CPU | Slowest task ratio | Paired wins | Decision |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| First grep | 2-pgo | 1.073× | 1.132× | 1.125× | 1.108× | 72/96 | Promote |
| First JSON | 2-pgo | 1.243× | 0.941× | 0.931× | 0.927× | 26/96 | Keep incumbent |
| Repeat grep | 3-pgo | 1.114× | 1.078× | 1.079× | 1.013× | 55/96 | Promote |
| Revised JSON | 6-pgo | 1.173× | 1.174× | 1.213× | 1.095× | 85/96 | Promote |

[The initial run](results/initial/verdict) exposed a failure to generalize. The JSON training winner lost on all four validation tasks. That motivated a new set of parser and output changes, then [a second search](results/latest/verdict) with new JSON validation data. The loop automatically profiles, times, ranks and promotes given variants. The source changes between searches were written separately. The first snapshot predates the extra JSON plans and datasets. Its hashes describe that earlier run.

The 12 grep binaries were identical across the searches. Their training rank changed. The repeat used the same grep cases, so treat it as a repeat on a noisy machine. Neither round made a head-to-head choice between the two grep finalists on validation data. The checked-in defaults follow the second run. Its cgrep margin is modest, especially the 55/96 win count.

### Validation in the second run

| Task | Previous ms | Finalist ms | Paired wall speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| Edge service output | 6.040 | 6.420 | 1.013× | 12/24 |
| Access denials | 5.069 | 3.952 | 1.192× | 15/24 |
| Completed tiles | 8.489 | 7.786 | 1.067× | 15/24 |
| Completion literal | 6.204 | 5.571 | 1.048× | 13/24 |
| Long episodes | 14.020 | 12.390 | 1.095× | 21/24 |
| Show metadata | 25.514 | 21.887 | 1.237× | 21/24 |
| Grid mode | 16.054 | 13.015 | 1.225× | 21/24 |
| Peak load | 18.146 | 13.446 | 1.146× | 22/24 |

The first row has a higher standalone median but a slight paired win. Small differences here are difficult to separate from host noise. [Search samples](results/latest/cgrep.holdout.csv) and [JSON samples](results/latest/cjq.holdout.csv) include all 96 pairs per tool.

## Broader evaluation

After both decisions, the [20-workload benchmark](../lab/README.md) compared the actual installed executables with the previous release, [Blood built from public source](https://github.com/anomalyco/blood/tree/be7b171416f1bac87becd98a04b8500d7f0d89c7), ripgrep 14.1.0 and jq 1.7. The timing harness checked the full output on every execution. For parallel tree searches it sorts lines after timing. See the [1,280 measurements](results/evaluation.csv) and [binary hashes](results/evaluation.sha256). The defaults rebuilt byte-for-byte on the measurement host.

The tuned pair improved 16 of 20 tasks over the previous release and 18 of 20 over Blood. The geometric mean speedups were 1.073× and 2.317× respectively. Across all 12 grep cases the gain over the previous release was 1.091×. Across all eight JSON cases it was 1.047×. This suite includes two training tasks, so the full result is a cross-check. The twelve independent package, log and telemetry cases alone gave 1.113× for search and 1.003× for JSON. Large-package filtering regressed from 7.73 to 8.95 ms. Both parallel compiler searches still favored Blood.

Times below are **median milliseconds** over 16 balanced rounds per command after two warmups. This older four-way harness reports ratios of medians. Wins compare the tuned and previous versions within a round. Keep these measurements separate from the paired promotion scores.

| Workload | Previous | Tuned | Blood | rg or jq | vs previous | vs Blood | Wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SSL dependencies | 14.75 | 13.99 | 44.73 | 42.01 | 1.05× | 3.20× | 11/16 |
| Library development packages | 12.61 | 13.01 | 17.54 | 22.46 | 0.97× | 1.35× | 8/16 |
| Architecture count | 13.32 | 12.43 | 16.91 | 19.81 | 1.07× | 1.36× | 10/16 |
| Lines containing `lib` | 13.13 | 11.51 | 18.01 | 29.40 | 1.14× | 1.56× | 10/16 |
| Service log output | 21.01 | 19.40 | 54.13 | 61.26 | 1.08× | 2.79× | 13/16 |
| Dense regex count | 24.60 | 16.05 | 130.11 | 149.76 | 1.53× | 8.11× | 16/16 |
| Error count | 10.90 | 10.67 | 12.45 | 15.89 | 1.02× | 1.17× | 8/16 |
| Large package filter | 7.73 | 8.95 | 25.61 | 258.62 | 0.86× | 2.86× | 6/16 |
| Package projection | 13.05 | 13.54 | 34.80 | 318.24 | 0.96× | 2.57× | 9/16 |
| Sections | 8.25 | 7.89 | 24.52 | 194.11 | 1.05× | 3.11× | 12/16 |
| Slow nodes | 10.97 | 10.17 | 39.48 | 293.86 | 1.08× | 3.88× | 11/16 |
| Sensor projection | 13.42 | 12.45 | 41.32 | 349.56 | 1.08× | 3.32× | 10/16 |
| Blood log regex | 23.03 | 21.32 | 43.06 | 76.19 | 1.08× | 2.02× | 12/16 |
| Blood array filter | 10.67 | 9.29 | 36.39 | 493.54 | 1.15× | 3.92× | 11/16 |
| Blood log regex count | 13.16 | 11.84 | 26.36 | 64.66 | 1.11× | 2.23× | 11/16 |
| JSON levels | 10.65 | 9.78 | 39.86 | 314.98 | 1.09× | 4.08× | 7/16 |
| JSON selection | 11.28 | 9.91 | 43.90 | 393.90 | 1.14× | 4.43× | 12/16 |
| 10,000 files | 24.61 | 21.50 | 27.47 | 43.23 | 1.14× | 1.28× | 11/16 |
| Public function search | 59.02 | 62.27 | 48.34 | 67.46 | 0.95× | 0.78× | 6/16 |
| Rare source literal | 35.70 | 34.67 | 30.56 | 34.02 | 1.03× | 0.88× | 12/16 |

Run `make compare-tuned` after `make tune` and [building the upstream tools](../README.md#reproduce). It uses the current installation and that search's exact starting executables. The original experiment used `TUNE_BASE=previous`. Reference archives and the independent Debian index are checksum-checked. This step needs network access on a fresh checkout.

## What the loop can change

Each search evaluates four source plans per program and three compiler settings per plan. The first search used JSON plans 0–3. The current search uses JSON plans 4–7. Both use grep plans 0–3. Adding a new source strategy requires code, tests and an update to the verified family. Plans depend on the query and data, never on a corpus filename or precomputed answer.

| Plan | cgrep | cjq |
| --- | --- | --- |
| 0 | Existing scan planner | Four-row parser with direct brace searches |
| 1 | Ask Linux to prefault regular file mappings up to 128 MiB | Predict three closing braces from the first record width, parse the fourth directly |
| 2 | Also sample up to 16 KiB of legal starts to choose a selective mandatory literal byte | Also repair individual key prefixes when spacing changes |
| 3 | Also count dense two-piece patterns using AVX2 masks and two borrow chains | Use direct brace search, per-lane prefix repair and learned scalar types |

All four newer JSON plans recognize whitespace between rows and retry the vector path after an exceptional row. They limit retries when consecutive batches fail. Plans 4 and 6 predict brace positions. Plans 5 and 7 use a direct search. Plans 6 and 7 additionally prepack short key prefixes and copy short spans with a guarded 16-byte operation. Only the logical output length advances. All plans include a fix for scalar replay after a speculative key-prefix update. Plan 0 is a control built from the current source. The historical incumbent is rebuilt separately from Git.

The native options are `-O3`, `-O3 -funroll-loops` and `-O3` with profile-guided optimization (PGO). All use `-march=x86-64-v3`. The PGO executable collects counts on the four training tasks only, then GCC rebuilds it in the same temporary directory and treats missing profiles as errors. The timed executable contains no counters. The input generator and runner are C17. POSIX shell drives builds and ranking.

## Selection and measurement

1. CLean verifies one snapshot. The [family proof](../Tuning.lean) checks the exact twelve generated entry points against the allowed plans. The [count proof](../Count.lean) models incoming subtraction borrows and legal shifted loads. The [projection proof](../Projection.lean) bounds the predicted window, recovery positions and short copies. The generated C from the [promotion rule](../policy.c) is compiled into the live judge.
2. Run the differential tests and check all source configurations under sanitizers. Generate reference stdout with ripgrep or jq. The timer requires exit zero and byte-for-byte equality for both programs every time, including warmups. Both always receive `--strict-fast`, which disables delegation.
3. Screen all 12 recipes per tool on four [training tasks](workloads.h) with six measured pairs per task. Two tasks across the tools come from Blood. The others use gateway logs, queues and JSON records. In the second search, the airport and risk projections from the first holdout replaced orders and temperature in training. Skip byte-identical rebuilds of the incumbent when forming the shortlist. Race the top two remaining recipes for 14 fresh pairs per task. Rank on wall speedup, breaking ties by CPU speedup and then recipe name. Only these training scores determine the finalists.
4. Freeze both choices, check the executable hashes, then generate and checksum the [holdout](inputs.sha256). Search uses edge and rendering logs in both runs. Initial JSON validation uses flight schedules and asset audits. The second JSON evaluation uses two previously untouched schemas, a podcast catalog and grid readings. Compare one finalist per tool with its own baseline for 24 pairs per task on four tasks. No second chance for the runner-up.
5. [Lean proves](../Policy.lean) the C rule accepts exactly when aggregate wall speedup is at least 1.02×, aggregate CPU speedup at least 1×, every task at least 0.85× on wall time and the candidate wins at least 53 of the 96 wall-time pairs. The judge converts ratios to integer basis points before the decision. A 0.85× floor permits up to about 17.6% more elapsed time on one task. These practical thresholds do not establish statistical significance.

The [timer](../lab/command.h) starts before fork and ends after the parent drains the pipe and reaps the child. It uses CLOCK_MONOTONIC_RAW for wall time and wait4 for child user plus system CPU time. Each task starts with two warmup pairs. The child runs on one logical CPU, the parent can run elsewhere, and the order alternates within each task. All raw samples are retained. For each task take the median of paired baseline/candidate ratios, then the geometric mean across tasks. Displayed median process times are computed separately, so their quotient can differ. A speedup over 1 favors the candidate.

The proofs cover the specified models, entry points and scalar functions. They assume correct parsing, mask construction, scoring and measurements. Native intrinsics, GCC, the shell, I/O and the performance of a future run are outside the proof. Replay checks hashes, recomputes the rankings from raw timings and checks the finalists and verdicts. It cannot authenticate the machine that produced the timings. Repeated use of the published holdout makes it familiar. Use new inputs for a new independent claim.
