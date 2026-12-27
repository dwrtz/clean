# CLean asynchronous audio · 48 kHz to 44.1 kHz

**27 December 2026 · Linux x86-64 · AMD EPYC 9V74 VM**

The playback clock drives the converter. It receives exactly the requested number of frames on every valid pull. Capture publishes whole packets into a bounded single-producer, single-consumer queue. A filtered PI controller varies the number of input samples consumed per output sample. The signal path stays continuous as the rate changes. It takes an actual buffer fault to trigger the explicit discard and re-prime policy.

**The main result** is that a 300.024 ppm mismatch between the clocks caused two overflows in 30 simulated seconds with the rate held fixed. With feedback enabled the same clock pair had zero buffer faults. The controller averaged +300.099 ppm over the final eight seconds, keeping pre-pull occupancy between 88 and 115 frames over the playing portion of the run.

## Delay and headroom

A 24-frame target provided the lowest measured latency. In a controlled simulation using 8-frame capture and playback blocks, +80 ppm relative clock drift and 0–35 µs of capture delivery jitter, mean sample age at playback request was **0.600 ms**. At 1 kHz the HiFi filter adds about 0.072 ms, for an estimated **0.672 ms** before computation, device queues and hardware conversion. This is a modeled signal-path delay. It excludes the physical DAC and ADC.

For the shared VM, the more useful starting point is a **256-frame target and 1,024-frame capacity**. This keeps the nominal target at 5.33 ms while reserving room for a delayed playback thread. The stereo state uses 10,496 bytes. Both recorded callback orders replayed without buffer faults at this setting. The direct 15-second run also had no queue faults. The host still missed 89 capture and 145 playback release deadlines. A sound card may underrun even if this software queue has enough data.

## Deterministic clock experiments

The clock lab drives the actual C API from a discrete-event timeline. It timestamps capture separately from delivery and uses a 1 kHz quadrature probe. Packet delivery is ordered. A packet that catches an earlier delayed packet arrives in the same burst. The converter receives no clock timestamps or true drift values.

| Case | True final ppm | Mean command, ppm | Command SD, ppm | Pre-pull range, frames | Mean age, ms | Under / over |
|---|---:|---:|---:|---:|---:|---:|
| Nominal | 0 | −0.003 | 0.560 | 88–105 | 2.168 | 0 / 0 |
| Faster input | +300.024 | +300.099 | 0.506 | 88–115 | 2.166 | 0 / 0 |
| Slower input | −299.970 | −300.067 | 0.802 | 78–104 | 2.167 | 0 / 0 |
| Drift reversal | −249.995 | −249.889 | 3.469 | 68–116 | 2.216 | 0 / 0 |
| Packet jitter | +180.009 | +179.387 | 12.451 | 60–126 | 2.502 | 0 / 0 |
| Capture outage | +180.009 | +181.404 | 5.114 | 65–122 | 2.271 | 1 / 0 |
| Correction saturated | +2,000 | +873.450 | 262.398 | 90–512 | 6.912 | 0 / 2 |
| Low latency | +80.002 | +80.176 | 0.816 | 17–32 | 0.600 | 0 / 0 |
| Fixed ratio | +300.024 | 0 | 0 | 90–256 | 3.654 | 0 / 2 |

Means and standard deviations cover successful pulls in the final eight seconds. Ranges cover successful pulls throughout the trial. Age starts at the simulated capture instant of the first requested sample and ends when that playback block is requested. It includes capture packet formation and delivery delay. The converter consumes from the original fractional time position.

Most runs use 16-frame capture packets, 32-frame playback pulls, a 96-frame target and a 256-frame ring. The reversal changes the source from +270 to −230 ppm at 20 s with the sink at +20 ppm. The jitter case injects uniformly distributed delays up to 650 µs. The 50 ms capture outage at six seconds required one re-prime. The first successful pull followed 50.8 ms after the first underrun. The controller concealed 2,240 output frames after startup.

The saturation case deliberately exceeds the default ±1,000 ppm correction authority and uses a 512-frame capacity. Even at the limit the FIFO accumulates approximately 48 additional frames per second. The test confirms bounded operation and recovery when a stable average depth is impossible.

## Timer threads and callback-order replay

Two POSIX threads ran on normal Linux scheduling at 48,010.560 Hz and 44,096.472 Hz with 32 frames per callback. These are timer-emulated devices sharing a test timebase. No audio device was available. One deadline miss means callback completion after the next scheduled release. Late callbacks catch up.

| Duration | Target / capacity | First audio, ms | Capture / playback misses | Under / over | Concealed after startup |
|---|---:|---:|---:|---:|---:|
| 12 s | 96 / 256 | 2.262 | 41 / 56 | 3 / 2 | 608 frames |
| 15 s, recording A | 96 / 256 | 2.263 | 29 / 14 | 4 / 1 | 320 frames |
| 15 s | 256 / 512 | 5.932 | 41 / 30 | 0 / 1 | 480 frames |
| 15 s, recording B | 256 / 1,024 | 5.890 | 89 / 145 | 0 / 0 | 0 frames |

Load varied between runs. For a controlled comparison, the replay harness re-executed the converter in the same 43,174 recorded callback-entry positions for each trace, excluding the time needed to execute the replay itself. The two traces reflect distinct host scheduling delays.

| Target / capacity | Target time | Recording A under / over | Recording B under / over |
|---|---:|---:|---:|
| 96 / 256 | 2.00 ms | 4 / 1 | 7 / 10 |
| 96 / 2,048 | 2.00 ms | 3 / 0 | 4 / 0 |
| 224 / 2,048 | 4.67 ms | 1 / 0 | 1 / 0 |
| 256 / 512 | 5.33 ms | 0 / 0 | 1 / 4 |
| 256 / 1,024 | 5.33 ms | 0 / 0 | 0 / 0 |
| 256 / 2,048 | 5.33 ms | 0 / 0 | 0 / 0 |

At capacity 2,048, 256 was the smallest target on the tested 32-frame grid that passed both traces. A small target protects latency. A larger capacity can absorb a burst without raising the nominal delay. Neither trace establishes a universal minimum.

## Controller dynamics

The defaults use a 0.2 s smoothing constant, proportional gain 24 ppm per input frame, integral gain 7 ppm per frame-second, ±1,000 ppm rate authority and a 500 ppm/s slew limit. Integration stops in the direction of a saturated command. An underrun or overrun clears the loop and filter state. The implementation fades the last output toward zero, emits silence while re-priming, then fades in the first 32 valid outputs.

For the unsaturated, uniform-arrival approximation, each ppm of rate error changes depth by 0.048 input frames/s. With filtered depth error F, raw depth error e and drift d in ppm, the local model is

```text
de/dt = 0.048 × (d − u)
τ dF/dt = e − F
dI/dt = Ki × F
u = Kp × F + I
```

The continuous characteristic polynomial is 0.2s³ + s² + 1.152s + 0.336. Its poles are approximately −3.486, −1.059 and −0.455 per second. The discrete update at 32 frames has spectral radius 0.999670, corresponding to a slow time constant of about 2.20 seconds. This gives the loop time to average jitter. The 0.2 s smoothing constant does not add 0.2 s to the audio path. The linearized model excludes hard limits, saturation, packet quantization and gaps. The [native clock test](../tests/clock_check.c) checks the linearized stability criterion at each constant block size from 1 to 4,096.

## Processing cost and fidelity

GCC 14.2, AVX2/FMA, float32, 8,192 timed pulls per configuration. The performance driver delivers the due capture packets and then requests the next output on a single driving thread. Additional FIR workers poll private slots. The capture clock is +200 ppm relative to the output. The test excludes device I/O and pacing.

| HiFi channels × playback frames | Threads | Pushes plus pull p50 | p99 | Output Msamples/s | Stream bytes |
|---|---:|---:|---:|---:|---:|
| 2 × 8 | 1 | 0.491 µs | 0.661 µs | 28.69 | 4,096 |
| 2 × 32 | 1 | 1.683 µs | 2.503 µs | 30.00 | 4,352 |
| 2 × 32 | 2 | 1.222 µs | 1.753 µs | 37.05 | 5,952 |
| 8 × 128 | 1 | 25.107 µs | 85.897 µs | 33.45 | 26,368 |
| 8 × 128 | 4 | 9.524 µs | 28.172 µs | 92.17 | 38,464 |
| 32 × 128 | 4 | 35.332 µs | 111.255 µs | 83.98 | 145,024 |

The smallest benchmark used the standard 96-frame target, separate from the 24-frame low-latency simulation. Working storage excludes shared read-only coefficients, host I/O buffers and OS stacks. The single-thread 32-frame stereo trial had one compute overrun, with a 1.987 ms maximum versus a 0.726 ms period. The unpaced harness does not inject missed deadlines back into packet arrivals. The recorded timer traces cover this effect.

At fixed commands from −2,000 to +2,000 ppm, 16 tone probes measured a maximum HiFi passband error of 0.00505 dB and worst stopband output of −97.99 dB relative to input. At the tested offsets through ±500 ppm the worst stopband probe was −111.86 dB. These are sampled frequencies and fixed commands. Continuously varying commands can modulate the output. The measured HiFi AVX2 peak absolute error against independent float64 interpolation was 3.49 × 10⁻⁷.

## Verification boundary

Lean 4.24.0 checked 53 ASRC theorems in addition to the original 39. The ASRC model covers exact cursor carry, nominal-rate equivalence, wraparound, admission, input windows, packed helper storage, the fractional occupancy equation and abstract FIR correspondence. It assumes correct FIFO publication and a deterministic kernel. The signed clamp model abstracts the actual floating-point control loop.

The native suites passed ASan, UBSan and TSan. The allocation test observed no direct heap activity during streaming and verified cleanup across 13 injected ASRC startup failures. LeakSanitizer was disabled in the execution environment. Native tests also covered stalled helpers, concurrent queue pressure, 32-bit wraparound, planar and interleaved reuse, odd channel counts, ±2,000 ppm and 4,096-frame requests. Spectral measurements, scheduler behavior and closed-loop performance are empirical.
