# SAD benchmark

Use trusted kernel objects in an isolated Linux x86-64 process with OS-enabled AVX2. Dependencies are Python 3.10+, GCC, binutils and glibc. The benchmark runs native code. The caller is responsible for matching both input digests to the checked objects in the proof records.

From the package directory, substitute your object paths. The output directory must be new.

~~~sh
python3 bench/run.py --scalar /path/to/scalar.o --avx2 /path/to/avx2.o --out run-01
python3 bench/run.py --replay run-01
~~~

Each object must define exactly one public symbol, sad_scalar or sad_avx2, and have no unresolved imports. The ABI is uint64_t kernel(const uint8_t *, const uint8_t *, uint32_t). GCC compiles the harness and links the two supplied objects with LTO disabled. It does not compile the kernels. The manifest identifies both object files, the linked benchmark and the runner environment. Compare the two kernels under the same ISA and compiler options.

## Reading the result

Summary times are arithmetic means of 30 per-block call times. A ratio above 1 favors AVX2. The weighted score divides two weighted mean times. The final seven length-specific probes have no weight. The summary reports whether the weighted speedup lower limit exceeds 1.02 and whether the upper limit on the maximum critical slowdown stays at or below 1.05. Results on a shared machine are exploratory even when both guards pass. Read the order, drift and lag-one correlation diagnostics before interpreting the interval. Never infer p99 latency from these batched means.

The JSON report also records each stratum's fraction of aggregate elapsed time, which can differ substantially from its fraction of calls. A fixed-length hot probe and a mixed workload of the same average size can have very different cache residency.

## Workload

| Stratum | Share of calls | Job bank |
|---|---:|---|
| tiny | 25% | 320 jobs. Each size from 0 through 63 appears five times. |
| short | 30% | 960 jobs. Every size from 64 through 1,023 appears once. |
| block | 30% | 60 jobs equally divided among 4,095, 4,096, 4,097 and 16,384 bytes. |
| large | 14% | 60 jobs equally divided among 64 KiB, 256 KiB and 1 MiB. |
| stream | 1% | Independent pairs of 1 MiB buffers rotating across at least 128 MiB total, strictly above twice the reported L3 or L4 size when available. |

Every length refers to one of two inputs. The first four banks contain 50% aligned pairs, 40% independent offsets in 0–63, 5% identical views and 5% views shifted by one byte. The shifted views partially overlap only when the length exceeds one. Random bytes, all-zero pairs and zero versus 255 pairs are shuffled among jobs. Aliases use shared random storage. Streaming jobs use disjoint aligned pairs. The seven fixed-size probes each call the same aligned random pair repeatedly. Critical comparisons cover tiny, stream, 31, 32, 33 and 4,096 bytes.

## Timing and replay

- Pin to the last CPU in the available affinity set or select one with --cpu. Input banks and pair order use separate recorded seeds. Use --seed INTEGER for deterministic input generation when debugging. Both kernels see identical jobs, and every bank cycles in the same order on every repetition.
- Check every result against the independent oracle before calibration and consume and validate batch checksums outside the timed interval. Use CLOCK_MONOTONIC_RAW. Scheduling, call overhead and the job loop are included.
- Calibrate the scalar kernel first, then the vector kernel separately so that faster code also gets a long interval. Target 18 ms per arm. Freeze whole-bank repetition counts before five warmup blocks and 30 measured blocks. Keep all valid samples, even times under 10 ms. Shuffle stratum order each block and balance the first kernel 15/15 within each stratum.
- A migration at a batch boundary invalidates the paired block. Record and retry, aborting above 10% invalid attempts. Clock failure, interruption, oracle failure or warmup migration aborts the run. Virtual CPU migration on the host may be invisible.
- For 10,000 bootstrap draws, resample complete paired blocks with replacement, keep all strata matched, and recompute ratios. Use linearly interpolated 2.5th and 97.5th percentiles. Compute the worst critical slowdown within each draw. Intervals reflect variation across blocks on this specific bank and worker. They do not measure uncertainty from different input banks or hardware.
- Replay verifies captured file digests, checks paired structure, recomputes the statistics with the recorded seed, and compares both summaries. It does not retime the kernels or authenticate the unsigned records. Use the original Python version for exact floating-point replay. Record new measurements separately.
