# CLean M14 · Scalar read performance under contention

**Removing the read mutex delivered the largest gains when many workers read the same key.** At eight workers M14 handled 433.10 / 401.59 million requests per second in the hot read-only case. The prior scalar implementation handled 15.86 / 15.43 million. For uniformly distributed read-only traffic M14 handled 288.29 / 342.42 million. In the latter case M14 also beat the same code compiled with a read lock by 8.85× / 9.11× in paired trials.

At 80% reads, eight M14 workers still beat eight M13 workers, but the picture changes when choosing a thread count. One M14 worker handled the hot 80% workload much faster than eight. Hot put latency also increased at eight workers. The best choice depends on the read fraction, key popularity and sensitivity to write latency.

Each pair of numbers gives **first run / replication**. See [the full tables](COMPARISON.md) for every worker count and both read and write latency.

## Eight workers

Throughput is the median aggregate rate in millions of operations per second. Ratios are medians of paired measurements. Read p99 values are nanoseconds in the separate latency experiment.

| Keys | Reads | M13 rate | M14 rate | M14 / M13 | M14 / locked M14 | M13 read p99 | M14 read p99 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Uniform | 100% | 28.72 / 25.67 | 288.29 / 342.42 | 10.60× / 11.47× | 8.85× / 9.11× | 2,774 / 942 | 190 / 171 |
| Uniform | 99% | 27.98 / 26.71 | 256.13 / 262.50 | 9.84× / 9.53× | 8.60× / 8.94× | 1,382 / 1,082 | 180 / 181 |
| Uniform | 80% | 23.27 / 22.62 | 67.93 / 59.66 | 2.88× / 2.65× | 2.85× / 3.02× | 6,410 / 1,211 | 230 / 200 |
| Uniform | 0% | 23.91 / 35.48 | 20.48 / 27.99 | 0.91× / 0.90× | 0.99× / 1.02× | — | — |
| Hot | 100% | 15.86 / 15.43 | 433.10 / 401.59 | 26.22× / 25.88× | 22.58× / 23.62× | 10,075 / 9,434 | 181 / 180 |
| Hot | 99% | 15.36 / 17.84 | 176.95 / 170.63 | 11.53× / 11.18× | 10.77× / 11.27× | 12,048 / 11,797 | 201 / 200 |
| Hot | 80% | 13.07 / 16.11 | 32.13 / 38.52 | 2.54× / 2.54× | 2.27× / 2.36× | 18,978 / 15,523 | 301 / 270 |
| Hot | 0% | 13.90 / 16.55 | 14.89 / 16.80 | 1.15× / 1.06× | 0.99× / 1.00× | — | — |

**Scaling.** At eight workers versus one worker on M14 itself, uniform read-only traffic improved by 4.14× / 4.65× in same-round comparisons. The corresponding ratio for 80% uniform reads was 1.02× / 1.14×. At 80% hot reads it fell to 0.30× / 0.42×. M14 improved over the previous eight-worker implementation even where adding workers hurt throughput.

**Write cost.** At 80% hot reads the eight-worker put p99 rose from 20.07 / 16.28 µs to 23.01 / 20.03 µs. At 80% uniform reads it fell from 7.59 / 1.50 µs to 1.82 / 0.86 µs. In the all-overwrite uniform workload M14 beat M13 in only three and two of the twelve eight-worker trials. The writer still needs a mutex and publishes a value through a sequentially consistent atomic store.

**Run variability.** Across 24 cases involving reads, M14 beat M13 on 285 and 286 of 288 throughput comparisons per experiment. For eight uniform readers the p10 to p90 range of paired speedups was 8.70×–12.30× in the first experiment and 9.57×–22.77× in the second. The read loop is fast enough that a 160,000-request trial can take less than a millisecond. Delays on a shared host can have a large effect. These are warm, repeated traces over a small table.

A worker had already finished by the time another started in 15 / 14 of 1,152 measured throughput blocks and 11 / 2 of 576 latency blocks. The main results retain them all. As a sensitivity check, restricting eight-worker uniform read-only rounds to those with a common active interval across workers in each of the three builds left 11 / 10 rounds. The paired M14 speedups over M13 were then 10.70× / 11.47×. Simultaneous intervals alone do not establish uninterrupted execution.

## What the comparison isolates

The scalar APIs share a signature. Each timed block gets a fresh 16-shard map prefilled with 49,152 keys. The harness inserts these keys in the same order and calls cm_collect on both M14 builds before releasing any workers. Only lookups and existing-key overwrites occur under the clock. Resize and reclamation costs, the M13 dispatcher and multi-request batch calls are outside this experiment.

| Implementation | Read path | Write path |
|---|---|---|
| M13 | Per-shard mutex and M9 table with separate key and value arrays | Same mutex and table |
| Locked M14 | M14 read loop surrounded by the shard mutex | M14 single-writer mutex and atomic values |
| M14 | Atomic root, key and value loads | Identical to locked M14 |

The M13 comparison measures the complete implementation change, including different layouts, indexing and instructions. The locked M14 build uses the same source as M14 with CM_LOCKED_READ enabled. It isolates the read mutex more closely. For write-only workloads both M14 builds follow the same write path. The variation between these two measurements is a control on timing noise.

The program links the archived M13 scalar implementation from batch.o, unit.o and allocator.o. Its receipt and agreement with the M12 archive are checked. GNU objcopy renames the scalar and batch entry points of the old implementation and the locked control. The .text bytes of each object are checked before and after renaming. The production M14 object is compiled with the verifier flags. Both maps, the control and the harness run in the same process for each worker count. Clang 19.1.7 compiled the harness and both M14 objects at -O3 with LTO off.

## Workloads and checks

Each block replays 160,000 deterministic requests. Workers split the trace into equal contiguous ranges. All use the same 64-bit keys, values and operation positions across implementations. Write density is exact in every 100 operations. For the hot workload about 90% of the accesses to existing keys target one popular key. Roughly 5% of all reads instead address distinct absent keys. A pseudorandom permutation generates the keys. The verifier independently checks the prefill set, absent-key domain, update counts, popularity, miss counts and final checksum in Python.

Each successful overwrite assigns one fixed new value for that key. A read must either miss the absent key and leave its output word untouched or return a valid value for the requested key. A thread that has seen or written the new value cannot subsequently observe the old one. Single-worker cases check read-after-write order exactly. The harness reads back every final mapping and checks each status and value outside the timed region. This oracle guards the benchmark. It does not detect every incorrect interleaving or prove linearizability.

## Clocks, pairing and uncertainty

- A persistent worker pool runs each width. Linux processor affinity places workers on the first 1, 2, 4 or 8 allowed logical CPUs and the coordinator on the last. On this AMD EPYC 9V74 host nine logical CPUs were visible. They were shared. Affinity does not reserve CPU time.
- The coordinator sets a common target 200 µs ahead and opens the barrier. Workers spin until the first CLOCK_MONOTONIC_RAW reading at or past that deadline. The measured block spans the first worker's start through the last worker's finish. It includes skew, any in-block descheduling and recording the reply for every operation. It excludes prefill, setup and checks. There are no per-call clock reads in the throughput pass.
- The latency pass measures each individual operation between clock readings, including instruction dispatch, the input read and output store. Timer overhead remains. The p50, p95 and p99 values use nearest ranks from all nanosecond counts pooled across six latency trials per case per run. The workers issue another request after receiving a result. These closed-loop timings exclude external queues and cannot be interpreted as the scheduled-arrival latencies measured in M13.
- Each pass starts with a warmup for each configuration. Every six measured rounds use all six possible orders of the three implementations, shuffled with a fixed seed. Within each round the case order is randomized. Throughput uses two such cycles. Replication repeats the schedule on the same host. Results retain every measured block. Replication only samples two periods of one system and does not establish portability.
- Medians of 12 throughput samples use the total number of requests per second, including puts and missed gets. Ratios pair methods within a workload and round before taking the median. Consequently a paired speedup may differ from dividing the two displayed medians. The interval between p10 and p90 describes observed variation and is not a confidence interval. Comparisons across thread counts share a round number but occur at different times within that round.

## Reproduce and inspect

Run these commands from the extracted project root with the reference C toolchain and Python 3.12.

```sh
python3 -B bench14/run.py --check
python3 -B bench14/run.py --pilot
python3 -B bench14/run.py > /tmp/clean-m14-fresh.json
```

The first command rebuilds the binary and checks its digest, exercises both passes for each locally available width and reconstructs both recorded summaries. The pilot runs the short validation without checking the archives. A new measurement requires at least nine allowed CPUs for all four widths and writes to a separate file.

[results.json](results.json) and [replication.json](replication.json) retain every block, including the separate warmups. The config.fields array defines the column order. Round −1 indicates warmup. Each latency histogram is a Base64-encoded zlib stream of ascending little-endian pairs, each an unsigned 64-bit nanosecond duration followed by a 32-bit multiplicity. An empty string indicates no samples. The decode function in [run.py](run.py) reconstructs these exact counts. Individual temporal order is discarded.
