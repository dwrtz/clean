# CLean M13 · How long should a caller wait to fill a batch?

**The age limit shortened the wait for a batch at low arrival rates. The queue and the machine still determined the tail.** No tested configuration met our 50 µs p99 and drain criteria in eight of nine trials in both runs. A throughput limit under that requirement remains undetermined.

## Decision rule and evidence

A trial passes if at least 99% of all requests complete within 50 µs of their scheduled arrival **and** at least 99% finish by the end of the offered-load window. The drain test catches a backlog that a tail percentile alone might hide. For a repeatable operating point we required at least eight of nine passes in each run. The 50 µs budget is an illustrative engineering target. The benchmark considers every load separately and assumes no monotonicity.

Two experiments crossed three arrival patterns, ten offered rates and nine methods. Each of the 270 configurations ran once for warmup and nine times for measurement in each experiment, totaling **429,981,696 measured requests**. In this report a pair is the first run / replication. Unless otherwise indicated each value is the median of nine per-trial values, so the p99 column describes a typical trial. The pooled late fraction instead counts **all** requests that exceeded 50 µs across those trials.

### Uniform arrivals with up to 64 requests or 5 µs of waiting

| Offered Mreq/s | Requests per call | Age triggers, % of calls | Wait p99, µs | Response p99, µs | Trial passes out of 9 | Pooled late, % |
|---:|---:|---:|---:|---:|---:|---:|
| 0.5 | 2.09 / 2.07 | 100.00 / 100.00 | 56.79 / 32.60 | 58.73 / 33.50 | 3 / 6 | 1.23 / 3.86 |
| 1 | 3.11 / 3.14 | 100.00 / 100.00 | 28.49 / 32.12 | 29.72 / 34.85 | 6 / 5 | 0.98 / 7.34 |
| 4 | 11.32 / 11.36 | 99.76 / 99.90 | 20.81 / 18.96 | 23.95 / 21.62 | 8 / 5 | 0.45 / 10.74 |
| 8 | 22.34 / 21.93 | 97.44 / 98.19 | 31.61 / 40.10 | 35.67 / 45.80 | 5 / 5 | 2.40 / 4.09 |
| 12 | 32.74 / 32.78 | 95.17 / 95.07 | 79.12 / 137.33 | 80.62 / 138.79 | 3 / 1 | 5.45 / 5.79 |
| 16 | 42.42 / 42.97 | 94.08 / 91.67 | 55.31 / 76.03 | 57.00 / 80.38 | 3 / 2 | 7.25 / 5.23 |
| 24 | 61.42 / 61.31 | 85.80 / 88.82 | 78.20 / 86.84 | 83.41 / 92.07 | 2 / 4 | 7.47 / 7.52 |
| 32 | 64.00 / 64.00 | 0.00 / 0.00 | 54.82 / 72.69 | 58.79 / 76.67 | 4 / 3 | 2.81 / 22.60 |
| 48 | 64.00 / 64.00 | 0.00 / 0.00 | 303.07 / 76.19 | 305.71 / 78.83 | 2 / 2 | 43.90 / 10.97 |
| 64 | 64.00 / 64.00 | 0.00 / 0.00 | 108.55 / 623.20 | 110.53 / 625.18 | 1 / 0 | 39.99 / 83.48 |

With two evenly fed queues at one million requests per second total, consecutive requests in a queue are 2 µs apart. Waiting for all 64 costs the oldest request 126 µs **before** service. A 5 µs trigger usually dispatches three. At 32 million requests per second, filling 64 takes about 3.94 µs, so the size cap wins even when the workers keep up. Neither case bounds the time spent waiting for a busy or descheduled worker.

| Uniform load | Method | Response p99, µs | Unfinished at window end, % | Within-budget rate, Mreq/s |
|---:|---|---:|---:|---:|
| 1 Mreq/s | Direct scalar | 36.84 / 65.13 | 0.00 / 0.00 | 0.99 / 0.98 |
| 1 Mreq/s | Fixed 64 | 132.82 / 134.34 | 0.78 / 0.78 | 0.37 / 0.37 |
| 1 Mreq/s | Cap 64, 5 µs | 29.72 / 34.85 | 0.02 / 0.02 | 1.00 / 0.99 |
| 32 Mreq/s | Direct scalar | 3,570.69 / 4,146.50 | 46.28 / 55.55 | 0.14 / 0.08 |
| 32 Mreq/s | Fixed 64 | 45.23 / 921.79 | 0.10 / 0.78 | 31.76 / 24.74 |
| 32 Mreq/s | Cap 64, 5 µs | 58.79 / 76.67 | 0.10 / 0.24 | 31.54 / 30.60 |

At 4 Mreq/s, the cap of 64 and 5 µs trigger yielded a median trial p99 of 23.95 / 21.62 µs. Its worst trial reached 112.70 / 4,198.06 µs. In the replication, 10.74% of all requests exceeded the budget despite the attractive median. At 8 Mreq/s, five trials passed in each run. That was the highest uniform load where any method won a majority of trials in both experiments. These observations justify a longer test.

### Longer confirmation runs

Screening all 270 configurations revealed only one with a pooled late fraction at or below 1% in each run. At 1 Mreq/s of uniform arrivals, cap 16 with a 5 µs age limit missed the deadline on 1,069 and 1,054 of 147,456 requests, about 0.72% each time. It passed six and seven of nine trials. This was an exploratory selection after examining the data.

We ran that candidate, the corresponding 64-request policy and direct calls over **eight times longer arrival windows**, from 16.384 to 131.072 ms. Each method got 27 trials per experiment, 131,072 requests per trial, with one separate warmup per method. Across two experiments that adds 21,233,664 measured requests. These fresh observations use the same workload family and a longer trace prefix. A proof build ran on other virtual CPUs during the first experiment. That build had finished before the replication. Neither experiment had exclusive use of the host.

| Method | Response p50, µs | Response p99, µs | Pooled late, % | Passes out of 27 |
|---|---:|---:|---:|---:|
| Direct scalar | 0.182 / 0.112 | 81.76 / 68.49 | 3.22 / 3.34 | 9 / 9 |
| Cap 16, 5 µs | 3.310 / 3.292 | 39.84 / 73.48 | 2.43 / 3.28 | 15 / 10 |
| Cap 64, 5 µs | 3.345 / 3.301 | 112.85 / 118.58 | 2.29 / 3.54 | 10 / 10 |

**None held the pooled 50 µs p99 target.** The winning short-window result did not persist. A useful next test would repeat on dedicated cores with scheduler tracing to distinguish queue buildup from preemption. These runs support a choice of mechanism for bulk traffic, but do not establish a reliable service capacity at 50 µs.

### Can a request miss the deadline without doing any map work?

Yes. A [clock-only control](clock.c) repeated the same 131,072 scheduled arrivals per trial at 1 Mreq/s with matching CPU affinity, a common start time, polling, completion logging and two reads of the same absolute clock for each serviced request. On seeing a due request, the worker immediately sampled the completion clock. This executable links no map, dispatcher or batch code.

Across 27 measured trials, **12 met the 50 µs p99 budget**. Those same 12 also met the drain criterion. The median trial p50 was 0.037 µs, the median trial p99 was 112.758 µs and the worst trial p99 was 2,465.477 µs. Among 3,538,944 scheduled events, 1.828% exceeded 50 µs and the pooled p99 was 205.203 µs. The slowest individual response took 6,086.100 µs.

The dispatch algorithm cannot guarantee prompt service if the polling loop itself runs late. This diagnostic gives evidence of delay elsewhere in the measurement path, including potential scheduling and virtualization effects. It ran in its own time interval. Its percentiles cannot be subtracted from those of the application, and it cannot isolate the cause of a particular stall.

The [clock archive](clock.json) retains all sorted latencies, including a separate first warmup. Each raw string decodes from Base64 and zlib to a little-endian unsigned 32-bit count of unfinished requests followed by 131,072 unsigned 64-bit nanosecond samples. The checker rebuilds the diagnostic and independently computes the pooled nearest rank from these samples.

### Checks on interpretation

- With ready bursts of 64, every dispatch hit its size cap, including the policies capped at 16. The timer never determined a dispatch. At 4 Mreq/s in the first experiment the four 64-request policies still showed median trial p99 values from 23.07 to 58.24 µs. Their replication ranged from 16.98 to 64.24 µs. This variation cannot be credited to the age setting.
- With a hot key and 16 Mreq/s, the scalar workers had 27.42 / 31.07% of requests outstanding at the window end. The cap of 64 with a 5 µs wait reduced that to 0.04 / 0.03%. Its median trial p99 of 92.33 / 54.47 µs still missed the budget.
- M12 timed already-assembled calls. This experiment times open-loop per-request responses, including batch collection. A scalar call also needs more clock reads and log entries per request than a grouped call in this harness. Transfer of absolute M12 rates to this setting would be misleading.

## Measurement method

1. Two persistent pthreads each own a FIFO. A worker reads from a prebuilt request array in ascending order of logical arrival. The queues share a fresh 16-shard map prefilled with 49,152 keys for each trial. Reads are about 80% of requests. One operation in five updates an existing key. The key generator and value changes match M12. There is no table growth in this experiment.
2. Synthetic timestamps are fixed before the trial. For global index i the arrival in nanoseconds is the integer part of i × 1,000,000 divided by the aggregate rate in thousands of requests per second. Uniform and hot traffic alternate workers, with hot traffic sending about 90% of requests to one key. Burst traffic rounds i down to a multiple of 64 and alternates whole groups between workers. The first arrival defines time zero. The window ends at the time the next request would be offered.
3. Each worker repeatedly samples CLOCK_MONOTONIC_RAW and checks due times against the wall clock. A slower consumer never delays scheduled arrivals. After a stall, all due items remain queued. The virtual queue holds the whole trial, with no dropped requests. This models independent arrivals without a producer thread, network, serialization or external handoff costs. Both workers spin while waiting.
4. The scalar control calls cm_get or cm_put directly. Fixed 64 waits for a full group then invokes cm_batch. Every queue has a multiple of 64 requests. On burst traffic the 64-request input is ready immediately. The adaptive paths use cm_dispatch at caps 16 and 64 with age limits of 1, 5 and 20 µs. The 64/0 variant also uses cm_dispatch and groups whatever has already arrived without waiting. No adaptive path forces an early flush at the end of the stream. A partial tail waits for its own timer. Every request completes and every reply is checked.
5. A poll sees at most the first cap eligible entries. Additional arrivals remain in FIFO order for later polls. Wait is measured from scheduled arrival through the poll that selected a request. Response time extends through return of the operation or entire group, including grouping, locking, map work and writes to output slots. A single completion timestamp covers the whole group. Wait and response percentiles are computed separately. A worker that wakes up late can dispatch after the timer expires.
6. We count requests unfinished at the window end directly from completion timestamps. All later replies still contribute to percentiles. Drained rate divides all completions by the longer of the offered window and time to the last reply. Within-budget rate uses the same denominator with only replies taking at most 50 µs. The throughput samples include pacing time. Rates and percentages in each summary are separate trial medians.
7. Per-trial request counts at 0.5, 1, 4, 8 and 12 Mreq/s are 16,384, 16,384, 32,768, 65,536 and 98,304. The five larger rates use 131,072 each. The offered windows span 2.048 to 32.768 ms in the sweep. Changing the window changes exposure to delays. A seeded schedule varies the order of traffic and rate blocks and rotates the methods so each occurs at every position once for each case. Exact replication kept the seed and binary. In the longer checks every method occupied each position nine times.
8. Linux exposed nine logical CPUs on an AMD EPYC 9V74. We pinned workers to 0 and 1 and the coordinator to 8. CPU affinity supplies no exclusivity. A native stress test overlapped the start of the first warmup sweep and a brief compilation ran during replication. The runtime recorded late starts against the original time zero. We kept every measured trial, including long pauses. No CPU scheduler trace was available to assign individual spikes to a specific cause.

## Validation and replay

The C harness checks each status and value against a two-value oracle. A key starts at its initial value. Every write to that key supplies the same changed value. A worker that has seen or written the changed value cannot subsequently see the old one. The harness reads back every final value, checks each completed group against its arrivals and trigger, and validates that every queued request returned once. These checks address benchmark correctness, with general concurrency reasoning covered by the Lean model.

After each trial the C runner sorts exact integer-nanosecond samples and extracts nearest-rank percentiles. The map archives preserve per-trial quantiles, fill histograms, budget counts, unfinished counts, first starts and last completion. They discard the individual timestamps. Python independently reconstructs the expected map checksum and workload counts, verifies the histogram totals, timing inequalities and deadline counts against the quantiles, and recomputes all summary metrics. Replaying the archived summary cannot recover individual timestamps.

Use these commands from the archive root. They require the pinned toolchain. The first needs three available CPUs and runs 27 fresh smoke cases. The remaining checks replay the archived data.

```sh
python3 -B bench13/run.py --check
python3 -B bench13/repeat.py --check
python3 -B bench13/confirm.py --check
python3 -B bench13/clock.py --check
python3 -B bench13/repeat.py
```

The last command lists all loads passing each repeatability threshold. The recorded sweeps are [results.json](results.json) and [replication.json](replication.json). The longer experiments are [confirm.json](confirm.json) and [confirm-idle.json](confirm-idle.json). The latter label identifies the interval with no concurrent project proof build. Fresh measurements can be written to new files.

```sh
python3 -B bench13/run.py > /tmp/clean-arrivals.json
python3 -B bench13/confirm.py > /tmp/clean-longer.json
python3 -B bench13/clock.py > /tmp/clean-clock.json
```
