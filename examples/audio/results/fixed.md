# CLean audio measurements

**48,000 → 44,100 Hz · 27 December 2026 · Linux x86-64**

Start with the 144-tap HiFi profile on one thread for stereo. It preserves audio through 20 kHz, adds 71.9 µs of group delay at 1 kHz, and processes immediately at any callback length. A 16-frame stereo call took 0.36 µs at the median and 1.16 µs at p99 in the timer-paced test. Its input period was 333.33 µs.

The conversion itself uses a small fraction of each block period on average. **This host still missed deadlines.** The measurements below separate signal delay, callback time and scheduling. No physical device or real-time kernel was available. These numbers describe a shared virtual machine, with no hardware round-trip measurement or worst-case latency guarantee.

## What costs latency

| Profile | Taps per output | Passband | 1 kHz delay | 10 kHz delay | Delay at band edge | Worst stopband RMS |
|---|---:|---:|---:|---:|---:|---:|
| Fast | 64 | 18 kHz | 63.6 µs | 80.1 µs | 224.3 µs | −96.4 dB |
| HiFi | 144 | 20 kHz | 71.9 µs | 90.5 µs | 504.6 µs | −117.2 dB |
| Linear | 144 | 20 kHz | 1,499.9 µs | 1,499.9 µs | 1,499.9 µs | −117.2 dB |

Fast and HiFi are causal designs derived by minimum-phase spectral factorization. The impulse peak varied from 64.3 to 86.9 µs for Fast and 73.5 to 96.1 µs for HiFi over all 160 input alignments. The first output time is zero. The peak occurs later. Linear provides nearly constant group delay across its passband.

HiFi's largest measured passband gain error was 0.00138 dB. Fast's was 0.00165 dB to 18 kHz. Fast is down 0.89 dB at 19 kHz and 7.54 dB at 20 kHz. Use it when this trade is acceptable. The worst stopband RMS is the largest output level relative to a unit complex tone from 22,050 through 24,000 Hz, averaged in power across the phase cycle and scanned at 1 Hz spacing. These are grid measurements of the realized coefficient bank. The separate tone checks include arithmetic rounding.

Period size often matters more than the choice between the two low-delay filters. If a host collects B frames before running the callback, the first sample can spend (B−1)/48,000 seconds waiting for the rest. At B = 16 that is 312.5 µs. Add frequency-dependent filter delay, wakeup and processing, plus the sink queue and hardware path. The converter itself accumulates no extra input block and needs no future input sample.

## Timer-paced stereo

Each row uses 3,000 scheduled starts on an absolute 48 kHz clock, HiFi, one thread and interleaved float32. Call times include preemption during the C function. Release-to-finish times also include wakeup delay and the input refresh. A deadline is the next intended start.

| Input frames | Period, µs | Call p50, µs | Call p99, µs | Release to finish p99, µs | Worst finish, µs | Missed deadlines |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 166.7 | 0.170 | 0.481 | 110.5 | 472.6 | 11 |
| 16 | 333.3 | 0.361 | 1.162 | 107.2 | 313.9 | 0 |
| 32 | 666.7 | 0.711 | 2.314 | 229.6 | 3,207.6 | 16 |
| 64 | 1,333.3 | 1.382 | 11.627 | 268.7 | 4,178.9 | 9 |
| 128 | 2,666.7 | 2.694 | 16.254 | 237.8 | 1,404.9 | 0 |

36 of 15,000 timer-paced stereo starts finished late. Two measured calls themselves exceeded their period. Timer wakeups, preemption and carryover from earlier delays are visible in the tail. A second run that polled the clock on a dedicated caller thread missed 84 of 15,000 deadlines, including six at 16 frames. The VM could still deschedule that thread. These trials were sequential, so system load could differ. Select the period on the actual target with its audio scheduler and measured high-percentile latency.

A separate 128-frame stereo run with one polling helper missed 0 of 1,200 timer-paced deadlines and 1 of 1,200 with the caller polling. With 16 planar channels and four total threads, the corresponding counts were 2 and 0. Keeping helpers spinning has a persistent CPU cost even while the caller sleeps.

## Throughput

These runs process warmed streams back to back. Output rates include all channels, the input refresh, two clock reads per call and a small checksum. They exclude external I/O. Time per call covers the conversion function only. The stereo kernel comparison uses 30,000 calls for automatic and AVX-512 runs and 10,000 for scalar.

| Stereo profile at 64 frames | Scalar p50 | AVX2 p50 | AVX-512 p50 | AVX2 output Msamples/s |
|---|---:|---:|---:|---:|
| Fast | 3.545 µs | 0.351 µs | 0.511 µs | 288.7 |
| HiFi | 8.793 µs | 0.781 µs | 0.781 µs | 139.2 |

The automatic path used AVX2/FMA on this Zen 4 host. HiFi was 11.3 times faster than scalar by median call time at 64 frames. Its measured throughput was 1,579 times the stereo stream rate. This ratio measures raw compute headroom, with no claim about scheduling thousands of concurrent streams.

For a single stream returned from one callback, the following matched runs used 8,000 calls per configuration. Thread counts include the caller. Helpers polled their private job slots.

| Channels × frames | Layout | One thread | Two threads | Four threads |
|---|---|---:|---:|---:|
| 2 × 64 | Interleaved | 140.5 | 102.0 | 134.0 |
| 2 × 128 | Interleaved | 148.7 | 170.3 | 98.7 |
| 8 × 128 | Interleaved | 151.9 | 208.5 | 142.8 |
| 8 × 128 | Planar | 157.0 | 218.6 | 213.3 |
| 32 × 512 | Interleaved | 144.5 | 146.1 | 188.4 |
| 32 × 512 | Planar | 154.8 | 159.1 | 208.0 |

All entries are millions of output samples per second. For tiny blocks, the dispatch threshold can keep all work local even if helpers are configured. On 8 × 128 interleaved, two threads delivered 1.37× the single-thread rate and consumed about 1.93 CPU seconds per wall second under load. Of 3,135,912 samples offered to the helper, 3,090,170 were used. The caller always advances the stream even when a worker is delayed. It can compute the entire range from its own snapshot.

**Independent channel groups** avoid the handoff when the downstream graph accepts separate plane groups. With eight channels and 128-frame blocks they sustained 154.3, 203.3 and 614.0 million output samples per second using one, two and four threads. The four-thread speedup was 3.98×. Each thread owns its channels for the whole run and the interval ends at the last completion. The harness verifies every sample against serial conversion in a separate phase. A mixer or sound card requiring a barrier every block would incur extra latency. Use the one-callback table for that case.

## Memory and correctness

- The caller supplies the input and receives output in its prefix. For HiFi stereo the stream reserved 5,376 bytes with one thread and 10,624 bytes with two. Storage is independent of duration and host block length. The active read-only coefficient table uses 84,672 bytes shared by all HiFi instances. System thread stacks and host I/O buffers are additional.
- One simulated hour at 48 kHz yielded exactly 158,760,000 output frames from 172,800,000 inputs. All 317,520,000 stereo output samples were bitwise equal across two different block partitions and worker schedules.
- Native tests covered irregular layouts, all 160 residues, guard samples, forced worker stalls and reset with an outstanding job. Direct allocation tracking verified one slab per stream and no processing allocations. All 11 injected creation failures unwound. ASan, UBSan and TSan passed. LeakSanitizer was disabled in this environment. The allocation audit excludes private allocations by dynamically linked libraries.
- The audio tests recovered 147 phase responses with impulses, checked a 1 Hz spectral grid, exercised 17 quadrature tones per profile and compared with independent float64 convolution. Maximum absolute error for the automatic kernel stayed below 2.3 × 10⁻⁷ on the test input.
- Lean 4.24.0 checked 39 theorems including the arbitrary-partition streaming result, coverage, causal access, scratch capacity and in-place bounds. The proof abstracts kernel arithmetic and assumes correct synchronization. It does not establish end-to-end C memory safety, spectral bounds or deadlines.

## Measurement record

The Linux VM exposed nine logical CPUs on AMD EPYC 9V74. GCC 14.2 built the C code at `-O3` with implicit floating-point contraction disabled and explicit SIMD FMA instructions. Threads used normal OS scheduling. No affinity, memory locking, audio driver or special priority was used for the recorded tables. No music or external media was used in validation.

This directory contains the raw timing and quality records. Run `make native-check` from `examples/audio/` to check the archived measurements and run the current tests. See [FIXED.md](../FIXED.md) for details and [the original results](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/audio/results) for the historical test logs.
