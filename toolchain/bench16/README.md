# M16 · Incremental growth experiments

[Explore the two runs offline](Performance.html) · [Primary harness](race.c) · [Replay and analysis](run.py) · [Run A](run1.json) · [Run B](run2.json) · [Page diagnostic](pages.json)

**The insert that publishes a replacement became much faster. The cost shifted to other calls.** With seven readers and 16 shards, the median publishing insert fell from roughly 48 µs to 0.43 µs. Calls lasting at least 100 µs fell by 71% and 77% in the two runs. Overall insert p99 and p99.9 increased, throughput declined, and the private successor raised requested storage sharply.

I would keep M16 optional. It looks useful when replacing large individual tables is the dominant source of pauses and memory is available. For a workload constrained by ordinary insert throughput, p99.9 or reserved memory, M15 performed better in these trials. A limit on migration steps alone cannot guarantee a response deadline.

## Results

Each pair shows run A / run B on the same shared x86-64 host. The primary live workload has one writer, seven readers with independent 64-lookup guards, and a collector. Values below use 16 shards unless otherwise specified.

### Which calls got faster?

Each latency pass timed 1,884,160 inserts per provider and run in this configuration. Only 700 published a new root. The publication measures include the whole insert call that changes the root, including any allocation, search and migration it performs.

| Insert measure | M15 | M16 |
|---|---:|---:|
| Publication median, µs | 47.460 / 49.123 | 0.451 / 0.411 |
| Publication p99, µs | 472.660 / 261.427 | 1.001 / 1.002 |
| Publication maximum, µs | 2,310.151 / 3,287.658 | 2.094 / 2.163 |
| All inserts median, ns | 100 / 90 | 200 / 200 |
| All inserts p99, ns | 340 / 330 | 471 / 461 |
| All inserts p99.9, µs | 0.771 / 0.651 | 2.073 / 9.724 |
| All inserts p99.99, µs | 125.956 / 114.309 | 57.015 / 50.655 |
| Median of ten trial maxima, ms | 1.013 / 0.295 | 0.280 / 0.271 |
| Slowest insert, ms | 4.491 / 3.288 | 9.188 / 4.044 |
| Inserts ≥10 µs | 1,231 / 1,153 | 1,471 / 1,618 |
| Inserts ≥50 µs | 520 / 440 | 219 / 193 |
| Inserts ≥100 µs | 284 / 243 | 82 / 56 |
| Inserts ≥1 ms | 52 / 25 | 43 / 5 |

The slowest insert in M16 was in a copying slice in A and an initialization slice in B. M16 had a lower single-trial maximum than M15 in only four and five of ten paired trials. The host was shared and these observations include descheduling. The medians of the individual trial maxima and the maxima across all trials answer different questions.

### Where did the work go?

| M16 phase | Calls per run | Median ns | p99.9 ns | ≥100 µs |
|---|---:|---:|---:|---:|
| Reserve and begin initializing | 710 | 601 / 561 | 95,571 / 152,235 | 0 / 1 |
| Continue initializing | 1,262,220 | 180 / 180 | 2,234 / 9,894 | 43 / 26 |
| Copy or mirror | 620,530 | 240 / 240 | 1,572 / 2,434 | 39 / 29 |
| Finish copying and publish | 700 | 451 / 411 | 2,094 / 2,163 | 0 / 0 |

Reserve includes the first 16-cell initialization slice. Publication includes the last copy slice. For only 710 observations the reserve p99.9 equals the maximum. M15 spends all migration work on publication. Its ordinary inserts had medians of 100 / 90 ns. The trace consists entirely of distinct insertions, so its M16 writer is continually preparing a future table after startup. Existing-key overwrites would change this balance.

### Throughput and sensitivity to shard size

The writer-only condition defers collection until the writer finishes. The seven-reader condition performs live sweeps. Rates are medians of ten trials in millions of operations per second. Relative throughput uses the median of within-round ratios.

| Shards | Readers | M15 inserts/s, M | M16 inserts/s, M | M16 rate vs M15 |
|---:|---:|---:|---:|---:|
| 1 | 0 | 15.98 / 18.41 | 13.34 / 14.26 | 73.7% / 75.1% |
| 1 | 7 | 6.75 / 7.27 | 6.25 / 7.02 | 85.4% / 90.7% |
| 16 | 0 | 17.06 / 18.42 | 10.89 / 10.84 | 64.3% / 61.3% |
| 16 | 7 | 7.75 / 10.75 | 5.63 / 6.56 | 69.1% / 73.5% |

| Shards | M15 reads/s, M | M16 reads/s, M | Paired ratio | M15 read p99, ns | M16 read p99, ns |
|---:|---:|---:|---:|---:|---:|
| 1 | 542.89 / 536.86 | 558.70 / 582.88 | 102.1% / 103.9% | 170 / 160 | 171 / 170 |
| 16 | 526.91 / 554.54 | 568.63 / 513.12 | 101.3% / 93.3% | 171 / 160 | 180 / 170 |

One shard required just four root replacements per trial, versus 70 across 16 shards. With a single large shard and seven readers the median publishing insert fell from 1.187 / 1.189 ms to 461 / 470 ns. The median trial maximum across all inserts fell from 4.157 / 3.668 ms to 0.353 / 0.311 ms. M16 reduced the worst insert of a paired trial in 19 of 20 rounds in this configuration. Even here, pooled insert p99.9 increased from 471 / 561 ns to 661 / 9,674 ns. Read throughput can vary with the length of the writer interval and the fraction spent at each table size.

### Memory and reclamation

The linker wraps explicit provider allocations and frees and tracks each live block by address. The counts include map metadata and all generations, including unfinished private allocations. Resident pages, allocator bookkeeping and harness storage are outside these figures. Peak is the median of the observed trial peaks during throughput measurement.

| 16 shards, 7 readers | M15 | M16 |
|---|---:|---:|
| Bytes after prefill and collection | 444,672 | 1,231,224 |
| Peak requested bytes | 9,455,928 / 9,062,704 | 25,446,792 / 25,971,096 |
| After final sweep | 8,407,296 | 25,184,640 |
| Of which private | 0 | 16,777,344 |
| After destruction | 0 | 0 |

Across both shard widths and both passes the 80 online M16 trials released all 2,960 retired generations before the writer finished. The corresponding M15 trials released 2,956 before completion and four in one final sweep after joining. The writer-only controls deferred all retirements. A private table has never been published and cannot be collected by the retirement protocol.

In a separate one-shard run we collected after every indicated checkpoint. Both implementations requested 8,405,256 bytes immediately after the 131,072nd insert published the new root. At insert 131,073 M16 reserved the next table, increasing the request by 16,777,224 bytes to 25,182,480. It held that much through 196,608 keys. The extra cost depends strongly on where growth stops. The explorer includes all 11 checkpoints for each provider.

## Page-fault diagnostic

The separate [probe](pages.c) measured per-thread minor page-fault deltas just outside the timed insert in four fresh processes per configuration. It ran one writer without readers or online collection. A control touched one byte per 4 KiB page of each new generation inside the allocation wrapper. This moves the initial cost of mapping pages to the allocating call. Both paths link the same provider object. Each row pools 753,664 inserts on 16 shards.

| Configuration | Total minor faults | Insert p99.9, ns | Worst insert, ms |
|---|---:|---:|---:|
| M15 | 15,428 | 521 | 0.595 |
| M16 | 31,480 | 2,493 | 0.381 |
| M16 with pages touched at allocation | 31,108 | 621 | 1.314 |

In the normal M16 diagnostic, 31,212 of 504,888 continuing initialization calls recorded a minor fault. Their median was 1,182 ns versus 150 ns for initialization calls without a fault. The control recorded zero faults during continuing initialization and all 31,108 during reservation. It improved the pooled p99.9 while increasing the maximum. M16 also prepares a successor beyond the final active capacity. That helps explain the larger number of page faults.

The diagnostic changes cache behavior and surrounds the timed call with two additional system calls. The fault counters cover the entire thread, including possible harness effects. This experiment shows a mechanism that can move costs between phases. It cannot attribute the full seven-reader tail to page faults. Shared-host variability was substantial, including a 54.6 ms one-shard diagnostic outlier in a call with no observed minor fault.

## Reproduction and interpretation

Run from the release root on Linux x86-64 with Python 3.12, Clang 19, GCC, GNU binutils and pthreads. Use the pinned environment for identical artifact hashes. The primary experiment requires nine logical CPUs for fresh full timings. Its smoke pass permits sharing with two or more CPUs. The diagnostic uses 4 KiB system pages. No external Python packages are needed.

```sh
python3 -B bench16/run.py --check
python3 -B bench16/pages.py --check
python3 -B bench16/view.py --check
```

The first command rebuilds the two providers and harness, verifies their bytes against the archived inputs, reconstructs all key streams and phase boundaries, audits both raw sweeps, recalculates every summary, and executes 16 fresh smoke trials. The second rebuilds and checks [the diagnostic](pages.py), reruns both memory series and one fresh process per fault configuration. The third verifies the explorer against its sources. Use the following commands for independent measurements.

```sh
python3 -B bench16/run.py --run 1 > /tmp/a.json
python3 -B bench16/run.py --run 2 > /tmp/b.json
python3 -B bench16/pages.py > /tmp/pages.json
```

**Inputs.** Each trial inserts 8,192 keys, collects retired storage, then inserts 188,416 more distinct keys. A fixed SplitMix-style 64-bit permutation supplies keys and values. Python regenerates the entire stream and checks uniqueness, nonzero values, expected capacities, private and published allocation sizes, and the final map checksum. Readers independently permute a 65,536-operation stream of pre-existing hits and about 5% verified misses. Every read checks success, value and preservation of the fallback. After workers join, the harness checks every mapping and all remaining allocations through teardown.

**Phase assignment.** The C harness precomputes a predicted phase for each insert from per-shard occupancy. The separate Python oracle derives the same predictions from the post-insert count. Each measured run validates the sequence of actual allocation sizes, retired counts, phase frequencies and the original indices and capacities at predicted publication and reservation points. Phases are inferred from the schedule to keep instrumentation outside the provider. The release's hook-based tests exercise the separate implementation paths.

**Pairing.** Runs A and B use different random schedules on a shared AMD EPYC 9V74 host. Each trial links both builds, with M15 symbols renamed while preserving its machine-code section. Both builds receive the same flags and inputs. Each condition starts with an unreported warm-up for each provider. Over ten measured rounds each provider occurs first five times. All measured outcomes are retained, including scheduling delays. Online trials had an interval common to all workers. With online collection, the coordinator polls writer progress each 1,024 inserts. The poller can combine notifications. A sweep that begins during the run can finish after the last insert. The archived counts distinguish these boundaries.

**Timing.** Reader and writer threads are pinned to distinct logical CPUs in the full runs. Throughput records elapsed intervals, including checking read values and posting progress. Insert throughput divides timed inserts by writer duration. The reader rate uses all completions across the span from the first worker start through the last reader completion. The operation-timing pass uses CLOCK_MONOTONIC_RAW around each call. The first and last read in a group include guard acquisition and release respectively. Wrappers add time on allocations and frees in both passes. These are synchronous calls without external queues. The two sweeps contain 320 measured trials, 30,146,560 inserts per timing mode, 1,236,491,328 reads in throughput mode and 322,119,168 individually timed reads.

**Archive format.** The config section describes field order, compiler inputs, schedules and independent oracle data. Each row of raw contains the case, counters, reader stream receipts, sweep timings, read histogram, five write histograms and individual reservation or publication observations. The case includes the pass, trial index, shard count, reader count and provider. Trial −1 is the warm-up. A histogram stores its exact maximum and a zlib-compressed Base64 stream of little-endian pairs of unsigned 64-bit numbers giving the bin and observation count. Writes use exact nanoseconds. Reads use exact times below 4,096 ns and 4,096 plus the floor of log2(ns) for larger bins. Quantiles use the nearest rank with the upper edge of coarse bins. The suffix q9990 denotes p99.9. A record in the separate fault archive additionally groups writes by presence of a minor fault in the observation interval.
