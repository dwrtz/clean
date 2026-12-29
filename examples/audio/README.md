# CLean audio · Two independent clocks

The capture device runs nominally at 48 kHz. The playback device runs nominally at 44.1 kHz. Each can have its own oscillator and callback schedule. The output callback pulls exactly the number of frames the device needs. A feedback loop estimates their relative drift from a bounded input queue and smoothly adjusts the conversion rate.

Start with [the interactive drift and jitter explorer](results/async.html) and [the measurement report](results/async.md). The explorer contains nine deterministic scenarios and two replays of recorded callback timing. It works offline. The fixed-ratio implementation remains available for a common clock or file conversion. Its interface and archived measurements are in [FIXED.md](FIXED.md).

## Run it

On Apple Silicon, run `make native-check` in this directory with Apple
Clang, then `./build/dual_clock --quick`. The native tests use scalar FIR
kernels. Non-spinning workers use [dispatch semaphores](src/bell.h).
The lifetime test wraps direct calls in a test translation unit on Darwin
and uses GNU ld interposition on Linux. The timer demo rechecks the
monotonic deadline after each relative sleep on Darwin. The Lean checks
cover the same transfers and stream arithmetic on both platforms. Thread
scheduling, system wakeups and timer behavior remain host assumptions.

Run these commands from `examples/audio/` on x86-64 Linux. GNU Make selects FTLC for the static library, programs and benchmarks. Use `make CC=gcc` to build everything with GCC. Both configurations require binutils, POSIX threads and libm.

```sh
make -j
./build/dual_clock 15 96 256 build/order.csv
./build/replay build/order.csv > build/replay.csv
./build/clock_lab build/trace.csv build/summary.csv
```

The arguments to `dual_clock` are duration in seconds, input target, ring capacity and optional timestamp log. Use `./build/dual_clock 15 256 1024` for more headroom. It runs two threads on independent absolute timer schedules. Capture runs at +220 ppm and playback at −80 ppm. The ASRC sees only frames and requests. Both timers use the host monotonic clock to simulate those devices. The 32-frame test signals are generated locally and discarded after processing.

The replay executable accepts the 32-frame timestamp logs produced by this demo. It tries several queue settings with the same recorded callback ordering. The clock lab instead runs a deterministic event timeline with programmable drift, jitter and loss. Neither program opens audio hardware. `build/cl48` remains a separate fixed-rate PCM pipe.

## Embed in a host

The complete API is in [include/cl48_async.h](include/cl48_async.h). Link the default static archive from this directory with `ftlc -O3 -Iinclude host.c build/libcl48.a -pthread -lm`. FTLC archives contain source. For a GCC host, first rebuild with `make CC=gcc` and link with `gcc`. [tools/dual_clock.c](tools/dual_clock.c) shows the full thread lifecycle and telemetry handoff.

```c
#include "cl48_async.h"

cl48_async *start_bridge(void) {
    cl48_async_config cfg = cl48_async_defaults(2);
    cfg.max_pull = 32;    /* largest playback callback in output frames */
    cfg.target = 96;      /* desired pre-pull input depth */
    cfg.capacity = 256;   /* power of two */
    return cl48_async_create(&cfg);  /* check for NULL before starting */
}

/* Capture thread. The host may reuse pcm immediately on return. */
size_t on_capture(cl48_async *s, const float *pcm, size_t frames) {
    return cl48_async_push(s, pcm, frames);
}

/* Playback thread. Every valid call fills exactly frames stereo frames. */
cl48_async_result on_playback(cl48_async *s, float *pcm, size_t frames) {
    return cl48_async_pull(s, pcm, frames);
}
```

- Use one producer and one consumer. They can run concurrently. Only the consumer polls `cl48_async_status` during operation. Stop both endpoints before reset or destruction. Finish with `cl48_async_destroy(s)`.
- Input and output are finite float32 values. A frame holds one sample per channel. All channels share a single fractional cursor. Both `*_planar` functions accept disjoint channel planes. A push can use one layout and a pull the other.
- A push accepts a whole packet, returns zero for a dropped packet, or returns `CL48_ERROR` for invalid input. An oversized packet is invalid. Do not retry a dropped real-time packet. The next playback callback handles the discontinuity.
- A positive-length pull up to `max_pull` returns `CL48_ASYNC_AUDIO`, `CL48_ASYNC_PRIMING`, `CL48_ASYNC_UNDERRUN` or `CL48_ASYNC_OVERRUN`. Submit the entire returned block in all four cases. Invalid pulls return `CL48_ASYNC_INVALID` without writing. Zero-length calls are no-ops.
- For sequential in-place reuse, push the input and then pull into the same array, with capacity for the larger block. Concurrent callbacks must own their buffers separately. Capture copies into one bounded planar ring. Playback snapshots each consumed range into reusable history storage, retires it, and writes directly into the host's output buffer. This transfer prevents capture from overwriting live FIR data.
- The stream performs two aligned allocations during setup. No allocation, blocking queue wait or thread creation occurs in push or pull. The two endpoints are already separate execution contexts. `cfg.threads` counts the playback thread and optional FIR helpers. Helpers use the same private mailbox and bounded local fallback as the fixed-rate implementation. `CL48_SPIN` dedicates CPU time to each helper. The default uses one playback thread and no helpers.

## Controller and sample timing

Let A be the number of published input frames before a pull of m outputs. Let D be the configured target in input frames. An input frame spans U = 147 × 2³² ticks. The fractional cursor r stays in [0, U). The nominal advance per output is S₀ = 160 × 2³². This representation preserves the exact nominal fraction.

1. Measure the continuous input depth as A − r/U. This removes the sawtooth from integer retirement. Sampling happens before each playback pull.
2. Set Δt = m/44100 and α = Δt/(τ + Δt). Update the low-pass estimate F by adding α × (A − r/U − F). The default τ is 0.2 s. F starts at D.
3. Set e = F − D. The proportional contribution is 24e ppm. The integral contribution accumulates 7eΔt ppm. Freeze integration when it would push further into a rate or slew limit, and permit unwinding. Bound the integral and output command to ±1,000 ppm by default. Limit changes to 500 ppm per second. Advance control time using the playback sample count.
4. For a command u in ppm, round S₀ × (1 + u × 10⁻⁶) to a 64-bit step S. A deeper queue raises the step. For each output j the newest input is floor((r + jS)/U). Retire floor((r + mS)/U) frames and carry (r + mS) mod U. The rate holds for one pull, including across internal tiles of at most 256 outputs.

At constant drift, the desired correction is one million times the relative clock ratio minus one, with both clocks first normalized to their nominal rates. The controller uses no input timestamps or knowledge of the true offset. Feedback can track the average frequency difference. The queue absorbs faster delivery variations. This design assumes ordered, contiguous PCM. A network transport must handle packet ordering and explicit missing timestamps upstream.

The HiFi profile uses a 144-tap causal FIR. Fast uses 64 taps and Linear uses 144. For fractional phases, four adjacent phase rows share input loads. Cubic Lagrange interpolation evaluates the fractional response. A shifted stencil near either edge keeps all four evaluations on the same input window, with less than one phase interval of extrapolation at the upper edge. Integer phases take the original exact kernel path. No future frame is needed by the FIR.

## Choosing delay and capacity

See [Preventing buffer faults](BUFFER.md) for the proven conditions, two measured callback traces and a command to check your own recording.

The default 96-frame target means **2 ms of nominal input queueing**. Capacity is separate from the target. Increasing it leaves the setpoint unchanged and gives a delayed consumer more room to recover.

| Configuration | Capture packet | Maximum playback pull | Target | Capacity | Nominal target time |
|---|---:|---:|---:|---:|---:|
| Small, controlled jitter | 8 | 8 | 24 | 64 | 0.50 ms |
| Default | 16 or 32 | 32 | 96 | 256 | 2.00 ms |
| More scheduling headroom | 32 | 32 | 256 | 1,024 | 5.33 ms |

These are starting points for measurement. Each target must cover ceil(max_pull × Smax / U), where Smax uses the configured positive ppm limit. Add reserve for the capture packet, late delivery and drift transients. Leave at least one maximum capture packet above the target, plus space for coalesced arrivals. If a full packet cannot fit just below the target, the stream can repeatedly overflow during priming.

Measure the smallest reliable target on the actual device. Packet age, the FIR delay, downstream buffering and hardware delay also contribute. For a fixed per-pull period, the occupancy controller sees a repeatable sampling interval. If playback block lengths vary, it still produces the requested count and scales control time by m. Large systematic changes in block pattern can shift the observed pre-pull depth.

The power-of-two capacity range is 8 through 1,048,576 input frames. Maximum pull is 1 through 4,096 output frames. Set `max_ppm` between zero and 2,000. Zero disables rate steering. The PI coefficients, smoothing time and slew are adjustable. Larger gains can convert transport jitter into audible modulation. Increasing the rate limit cannot recover missing audio or absorb an arbitrarily long stall.

## Loss, reset and monitoring

During startup the consumer outputs silence until it can begin at or above the target. If a pull lacks enough input, the consumer abandons the observed remainder and clears history, rate state and fractional phase. When the FIFO is full, capture rejects the whole packet and gates further writes until playback acknowledges the gap. Queued old data is then discarded. These policies avoid joining unrelated segments and bound stale latency.

On a discontinuity the consumer fades the last output to zero over at most 32 frames within the faulting block. Re-priming returns silence. Resumed audio fades in over 32 frames across calls. Concealment cannot restore the original waveform. Explicit reset starts a fresh stream without a fade.

The status snapshot includes the pre-pull and remaining depth from the consumer's observed snapshot, filtered level, applied ppm, step, phase, accepted frames retired by conversion, valid output frames, concealed output frames, discarded queued frames, rejected capture frames and helper counters. Counters for underrun and overrun count serviced events. Separate rejected frames can belong to the same overflow episode. A completed capture arriving during a pull can already have raised the true depth beyond the reported `after` value.

## Verification

```sh
make async-test           # SPSC, rate, signal and trace checks
make budget               # Check timing budgets, exact-fit boundaries and recorded faults
make static-check         # Both converters, sample transfers and signal quality with FTLC alone
make async-proof          # Both stream models, callback expressions and buffer loops
make check                # Both ASRC and fixed-ratio checks
make sanitize             # ASan and UBSan on both native suites
make tsan                 # TSan on both native suites
make build/async_bench
./build/async_bench > build/performance.csv
make async-lab            # Write fresh CSVs under build/
```

The default build uses `HOST_CC` (GCC) for the shared library, GNU linker wrapping tests and sanitizers. These targets compile the C source separately. To run the simulated devices with only FTLC and binutils, use `make build/dual_clock`. Native checks also require coreutils. The proof check builds the [native CLean driver](../../toolchain/README.md) and uses Lean 4.24.0. The benchmark links the production C archive. Run `make native-check` for the native suite alone.

[Async.lean](proof/Async.lean) proves arithmetic, FIFO and interpolation index invariants and abstract sample correspondence. [AudioBridge.lean](proof/AudioBridge.lean) connects seven C expressions to the admission, queue retirement and phase model. [Buffer.lean](proof/Buffer.lean) uses the push and pull guards to prove the queue budgets. The [binding recipe](proof/Bindings.clean) pins surrounding control flow and the supported header configuration. From the repository root, run `make mutations` to exercise six proof failures and three extraction failures.

The fixed and asynchronous paths share [inline C buffer loops](src/transfers.h). The ordinary CLean frontend verifies those functions during `make async-proof`. [Transfers.lean](proof/Transfers.lean) specifies both stereo channels, the input lane gathered into scratch and the worker result scattered into a single output lane. It also proves preservation of untouched cells. The build compiles the processor with each header. FTLC compares the two linked asynchronous test executables byte for byte. GCC compares the optimized processor objects.

The stereo count covers a ring push up to 1,048,576 frames, split at wrap when necessary. Gather and scatter cover up to 512 frames with a channel stride from 1 to 64. The proofs rely on callers supplying live, disjoint regions of the required lengths and initialized samples for reads. Sample copies are modeled as value transfers. No floating-point arithmetic or NaN payload behavior is specified. Run `make mutations` at the repository root to see the checker reject a bounds-safe duplicate channel.

[Stream.lean](proof/Stream.lean) models the fixed-ratio converter separately. Native thread safety, stability outside the linearized controller model, filter response and real-time behavior require separate verification. Native tests check the recorded traces, probe the FIR and interpolation response, and check the archived coefficients and report files against hashes.
