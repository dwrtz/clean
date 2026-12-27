# Timing a successful counter increment

Both projects implement the same locked counter contract. The driver checks each project's input and object hashes against its verification receipt, checks the shared contract and verifier hashes, and links each project's own `unit.o` and `allocator.o` with `timing.c`. GCC compiles the harness with `-O3 -fno-lto`. The verified objects retain their Clang 19 code.

## Recorded results

The run in `evidence/timing.json` used logical CPU 8 on a shared AMD EPYC 9V74 host with glibc 2.41. Nanoseconds per call are medians across 30 timed blocks for each implementation. The reported ratio is the median of 30 paired elapsed-time ratios, loop divided by counters. Values above one favor the implementation using `cl_copy`.

| Workload | Calls per block | Loop ns | Counters ns | Ratio | 95% bootstrap interval |
|---|---:|---:|---:|---:|---:|
| Update in place, width 256 | 2,097,152 | 1.45 | 2.03 | 0.713 | 0.703–0.738 |
| Grow 8 to 9 | 196,608 | 13.95 | 13.27 | 1.061 | 1.029–1.106 |
| Grow 256 to 257 | 32,768 | 182.73 | 71.15 | 2.578 | 2.423–2.641 |
| Grow 4,096 to 4,097 | 2,048 | 2,830.26 | 1,186.49 | 2.408 | 2.368–2.454 |
| Grow 65,536 to 65,537 | 128 | 55,012.27 | 28,893.98 | 1.884 | 1.860–1.990 |

The loop build won the in-place case. The counters build won all four growth cases. A deployment choice depends on the frequency and size of growth. The two in-place paths perform the same source operation, and neither calls a copy routine. The compiled functions have different register saves and layout. This comparison cannot isolate the cause of the in-place difference.

## What the timer covers

- For growth from width `n`, prepare an independent old allocation per call with `cl_alloc(n)` and write every word. Time one `bump(&items[k], n)` per owner. The timed operation includes `calloc` of the replacement, copying the prefix, setting the new bin to one, releasing the old block, and installing the replacement. The harness checks every copied word, the new bin, width, and return count, then calls and checks `destroy` outside the timer. This measures a batch of independent one-word growth operations on recently touched inputs.
- At widths 8, 256, 4,096, and 65,536 the respective batch sizes are 16,384, 2,048, 128, and 8 owners. Each block sums 12 batches at width 8 and 16 batches at each larger width. Between batches, allocation and validation run outside the timer. The allocator can reuse freed memory.
- The in-place case cycles through all bins of one prefilled 256-word object. A seeded offset chooses the starting index. The harness validates every final count before teardown.
- Each timed interval uses `CLOCK_MONOTONIC_RAW` and includes the caller loop and success accumulation. Process launch, input preparation, validation, and teardown are excluded. No overhead estimate is subtracted.

Each implementation and case has its own persistent worker, all pinned to one CPU and run sequentially. Both implementations receive the same payload within each pair. The driver shuffles case order each round, balances which implementation runs first, discards four warmup pairs per case from the estimates, and retains all measurements. A fixed seed drives the schedule and 10,000 paired bootstrap resamples per case. The percentile intervals describe sampling variation within this run. Shared-host interference, allocator state, serial dependence, and changes to the machine or workload may affect other runs. Raw times, order and half-run diagnostics, tool versions, hashes and disassembly are in the JSON.

## Code size and reproduction

The `counters` object contains 198 bytes of executable text, including 133 bytes for `bump`. It calls `cl_copy`, which delegates nonempty copies to libc `memcpy`. The `loop` object contains 214 bytes of executable text, including a 155-byte `bump` with a scalar load/store loop. Both link the same 79-byte allocator text. These sizes exclude libc.

From the `clv7` directory, rebuild the workers, validate the recorded schedule, and recompute the estimates with

```sh
python3 -B bench/measure.py --check evidence/timing.json
```

This checks the recorded data against the current harness and binary inputs. It cannot authenticate how the original times were obtained. To take a fresh measurement and preserve the recorded run, use

```sh
python3 -B bench/measure.py > timing-new.json
```
