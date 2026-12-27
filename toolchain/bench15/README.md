# CLean M15 performance experiments

Open [Performance.html](Performance.html) in any recent browser to compare the two runs offline. All rows use the same compiled executable with both providers linked. Each cell compares the same number of readers. The two runs used different randomized schedules on one shared machine.

## Results

**Reusing a guard for 64 reads preserved about 91% of M14 read throughput during growth with seven readers.** Median peak allocated bytes fell 43.4% / 44.2% across the two runs. Pinning every lookup separately preserved only 63.4% / 66.6% of M14 throughput. Reuse beat per-call pinning in all 16 paired throughput trials at that reader count with median gains of 1.42× / 1.32×. This supports using short guarded groups when a client already has a run of lookups to process. A guard held across an unbounded wait can delay collection indefinitely.

Each pair below shows run A / run B. Rates are millions of calls per second. Ratios use within-round pairs. Decimal MB measure requested bytes. The columns exclude unreported warm-ups.

### Throughput under growth

| Readers | Provider | M reads/s | Reads vs M14 | Reads vs deferred | M inserts/s |
|---:|---|---:|---:|---:|---:|
| 1 | m14 | 95.70 / 90.22 | 100.0% / 100.0% | 115.1% / 107.6% | 9.03 / 11.56 |
| 1 | scalar | 62.69 / 57.73 | 64.7% / 67.1% | 74.5% / 68.6% | 10.38 / 12.99 |
| 1 | guard | 83.48 / 99.13 | 91.7% / 98.3% | 104.5% / 99.4% | 8.23 / 13.13 |
| 1 | defer | 75.89 / 88.13 | 87.0% / 93.0% | 100.0% / 100.0% | 9.33 / 12.39 |
| 4 | m14 | 340.21 / 366.87 | 100.0% / 100.0% | 111.4% / 111.2% | 8.25 / 9.18 |
| 4 | scalar | 221.87 / 222.79 | 65.6% / 65.1% | 71.8% / 72.1% | 11.24 / 10.55 |
| 4 | guard | 297.94 / 326.35 | 85.1% / 93.2% | 100.7% / 102.7% | 10.73 / 10.64 |
| 4 | defer | 309.24 / 310.99 | 89.8% / 90.0% | 100.0% / 100.0% | 8.98 / 8.88 |
| 7 | m14 | 588.88 / 574.98 | 100.0% / 100.0% | 105.0% / 111.3% | 6.51 / 8.26 |
| 7 | scalar | 378.30 / 387.69 | 63.4% / 66.6% | 66.5% / 73.3% | 8.26 / 9.18 |
| 7 | guard | 533.30 / 492.15 | 90.8% / 91.5% | 95.8% / 96.8% | 10.45 / 8.75 |
| 7 | defer | 554.28 / 523.82 | 95.3% / 89.9% | 100.0% / 100.0% | 6.74 / 7.94 |

With seven readers the guarded online path retained 95.8% / 96.8% of throughput for the same code with reclamation deferred. Individual paired outcomes varied substantially. Against M14 the range was 0.76–1.14× in A and 0.74–1.22× in B. All growth runs had a common execution interval across their readers and writer. A different number of read calls completed in each trial. Avoid interpreting a larger insert rate as a pure writer optimization.

### Allocation and latency with seven readers during growth

| Provider | Peak MB | MB before final sweep | MB after sweep | Read p99, ns | Insert p99, ns | Insert p99.9, ns |
|---|---:|---:|---:|---:|---:|---:|
| m14 | 16.255 / 16.255 | 16.255 / 16.255 | 8.391 / 8.391 | 161 / 180 | 341 / 400 | 480 / 551 |
| scalar | 8.932 / 8.932 | 8.407 / 8.407 | 8.407 / 8.407 | 180 / 190 | 351 / 400 | 881 / 8,191 |
| guard | 9.194 / 9.063 | 8.407 / 8.407 | 8.407 / 8.407 | 170 / 180 | 351 / 391 | 721 / 1,092 |
| defer | 16.272 / 16.272 | 16.272 / 16.272 | 8.407 / 8.407 | 171 / 181 | 360 / 390 | 681 / 591 |

All 192 measured growth trials with an online collector freed all 64 retired tables in sweeps completed by the end of the writer interval. Together these runs reclaimed 12,288 generations before joining, leaving zero retired generations for a final sweep. Each deferred trial freed its 64 after joining. M15 used 16,576 more bytes than M14 at equal final capacity. Individual seven-reader guarded peaks ranged from 8.93 to 10.24 MB in the throughput trials. Scheduling and guard duration can affect the peak.

Insert p99.9 rose for the guarded path compared with M14. The 8,191 ns scalar result is the upper edge of the 4,096–8,191 ns bin. The longest observed guarded insertion with seven readers lasted 34.32 ms in run B. The measurement cannot distinguish scheduler delay from work inside that call. A p99 target alone would miss these events.

### Warm read throughput

| Readers | Provider | M reads/s | Reads vs M14 | Read p99, ns |
|---:|---|---:|---:|---:|
| 1 | m14 | 80.45 / 87.86 | 100.0% / 100.0% | 180 / 201 |
| 1 | scalar | 60.46 / 61.90 | 71.5% / 71.5% | 181 / 210 |
| 1 | guard | 85.24 / 78.60 | 93.4% / 86.9% | 181 / 201 |
| 4 | m14 | 299.74 / 289.91 | 100.0% / 100.0% | 160 / 170 |
| 4 | scalar | 157.35 / 195.51 | 70.9% / 68.2% | 170 / 180 |
| 4 | guard | 272.79 / 265.85 | 95.2% / 93.6% | 160 / 170 |
| 7 | m14 | 488.98 / 457.94 | 100.0% / 100.0% | 160 / 161 |
| 7 | scalar | 303.25 / 307.61 | 61.4% / 64.9% | 170 / 170 |
| 7 | guard | 470.58 / 458.10 | 93.3% / 94.0% | 170 / 161 |

One of the twelve warm M14 throughput trials with seven readers lacked an interval in which all readers overlapped. The tables retain it. This benchmark uses a different stream, worker layout and harness from M14’s earlier study. Compare providers within these trials.

The 600 measured trials include 1,561,627,072 throughput reads, 524,320,768 individually timed reads and 35,389,440 inserts in each mode. All trials checked the final map and ended with zero tracked allocations.

## Reproduction

From the archive root, set CLANG to the pinned Clang 19 binary if needed. Linux x86-64, Python 3.12, GCC and GNU binutils are required. Run

```sh
python3 -B bench15/run.py --check
python3 -B bench15/view.py --check
```

The first command rebuilds both map objects and the harness, compares hashes, checks both recorded sweeps against independently generated key streams and allocation sizes, recomputes all summaries and executes a fresh pass across all configurations in both measurement modes. The timing numbers vary across passes. The archived hashes depend on the original compiler, linker and libraries. The second command checks that the standalone explorer matches the archived data.

To make new measurements, reserve nine logical CPUs if possible and run these commands. The actual host used nine pinned logical CPUs on a shared AMD EPYC 9V74 virtual machine. Host scheduling, frequency variation, cache placement and hypervisor contention can all affect the results.

```sh
python3 -B bench15/run.py --run 1 > /tmp/first.json
python3 -B bench15/run.py --run 2 > /tmp/second.json
```

Use `--pilot` for one pass through the matrix. The replay and pilot permit CPU sharing with a minimum of two logical CPUs. Fresh full sweeps require at least nine.

## Implementations

| Name | Read path | Collection policy |
|---|---|---|
| m14 | Original M14 cm_get | Only after all users finish |
| scalar | M15 cm_get, temporary pin per call | Concurrent pass on growth notifications |
| guard | M15 cm_pin, 64 cm_lookup calls, cm_unpin | Concurrent pass on growth notifications |
| defer | Identical M15 guarded reader | Only after all users finish |

The deferred control estimates the incremental cost of a collector running alongside the same guarded code. The M14 comparison also includes the effects of guard ownership, map layout, object placement and the additional retirement bookkeeping in M15. A guard amortizes entry and exit across 64 sequential, independently visible lookups. It does not make them a snapshot. All providers use one active map with 16 shards. M14 symbols are renamed for linking and verified to preserve their machine-code section. We compile both original providers with the same pinned flags and keep LTO off.

## Protocol

**Steady state.** Preload 49,152 keys, collect the retired tables, then issue 262,144 calls per reader on a warm map. No writer or collection runs during that interval. The guard and defer paths are identical here so the latter is omitted.

**Growth.** Preload 12,288 distinct keys, compact the map, and release 1, 4 or 7 readers and one writer at a common clock target. The writer inserts another 184,320 distinct keys without pauses or reader barriers. Every reader continues in groups of 64 until that writer signals completion. The table undergoes four growths per shard. Readers probe the original key population and a disjoint miss stream, so every outcome can be checked even during migration. They do not sample keys being inserted. The number of reads varies with the relative speeds of the writer and readers.

The coordinator polls a progress counter, updated every 1,024 successful inserts except at the end. Each change triggers an M15 collection attempt on the online configurations. Slow scans coalesce notifications. Deferred controls poll the same counter and skip the call. The writer publishes the stop flag just after its last timed put. A sweep already underway can finish later. We separately count tables freed by sweeps completed before the last put, by all sweeps during the run, and by a final cleanup after joining. No background helper persists beyond the trial.

The lookup stream has period 65,536 per reader with approximately 5% misses. Both key generation and the choice of existing key use a fixed 64-bit permutation over independent counter ranges. Each timed read checks its status and value, including the unchanged zero fallback on misses. Each insertion must succeed. After the run we check every mapping against its expected value and hash the final map. The Python oracle independently rebuilds each stream fingerprint, checks all inserted keys and values, counts misses per period, derives shard sizes and capacity trajectories and validates each final checksum.

**Timing.** Readers occupy the first available CPUs, the writer the next and the coordinator the last. The throughput pass uses CLOCK_MONOTONIC_RAW only at boundaries, aside from recording collection times on the coordinator. Read throughput divides all reader completions by the time from the first reader or writer start to the last reader finish. It includes the readers' final partial overlap with the writer and any scheduling delays. Writer throughput uses the writer's own interval, including migration and progress notifications. The latency pass separately times every call including clock overhead. For guarded reads acquisition is charged to the first lookup and release to the last. The p99 of a read cannot predict the time for an entire group. Operation latencies omit external queues, verification and histogram updates. The write p99 includes insertions that trigger growth, although 64 resize events among 184,320 calls are too rare for p99 to represent their full cost.

**Memory.** Linker wrappers record requested allocations and releases with a mutex around a small accounting table. They track the original map objects, start before creation, reset the peak after prefill and check a return to zero on destruction. Peak counts a new table while the writer builds it privately. Metadata and active tables are included. Allocator headers, memory cached by the allocator, resident pages and harness storage are excluded. This bookkeeping adds cost to allocation and free. No wrapper is on the ordinary read path.

**Pairing.** Each configuration has one unreported warm-up followed by two position-balanced cycles, six rounds for the three warm variants or eight rounds for the four growth variants. The provider at every position changes across a cycle. Case order varies by round. We retain every scheduled measurement, regardless of preemption. Rates and memory values are medians. A relative throughput figure is the median of within-round ratios and may differ from the ratio of two displayed medians. Latency quantiles pool the per-operation counts across rounds. These are synchronous, closed-loop calls on a shared host. The data cannot establish an open-loop latency guarantee, a bound for a paused writer or guard, or performance for arbitrary table sizes and access patterns.

## Archive layout

In each JSON archive, config records all build fingerprints, field names, schedules and oracle outputs. Host metadata describes the measurement environment. Raw rows are ordered arrays containing the following six items.

1. Measurement pass, round index (-1 denotes warm-up), workload, reader count and provider.
2. The counters named by config.fields, in order. Writer times use nanoseconds from the common start target. Mid bytes are sampled after all workers return, before the final sweep.
3. Reader start and finish times, completed calls, trace fingerprint and misses per period for each reader.
4. For every sweep, the observed insertion counter, start and end times and number of released tables.
5. Read histogram.
6. Insertion histogram.

Each histogram stores the exact maximum and a Base64-encoded zlib stream of little-endian pairs of a 16-bit bin and 64-bit count. Bins below 4,096 are exact nanoseconds. A bin above that threshold denotes the floor of log2(ns) plus 4,096. Quantiles in these latter bins report the upper edge. Throughput-pass histograms are empty. In the summary q990 denotes p99 and q999 denotes p99.9.
