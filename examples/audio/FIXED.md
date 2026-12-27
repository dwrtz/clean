# cl48 · CLean multirate audio

A fixed-rate 48,000 Hz → 44,100 Hz converter for one to 64 synchronized float32 channels. The C11 library processes arbitrary input blocks in place, including single frames. It carries fractional timing and filter history across calls. This directory includes a raw PCM command, a Lean 4 model, filter sources, tests, measurements and two offline interactive reports.

**For live stereo, start with HiFi on the audio thread.** Pick the smallest host callback that meets your measured deadline budget. HiFi adds about 72 µs of group delay at 1 kHz. Fast saves about 8 µs there and uses less than half the taps, with an 18 kHz passband. There is no wait to fill a 160-frame period or a 512-frame scratch tile.

Open [the timing explorer](results/timing.html), [the filter explorer](results/response.html) or [the measurement report](results/fixed.md). The explorers run locally without a server.

## Build and run

Run these commands from `examples/audio/` on x86-64 Linux with GNU Make, FTLC, GCC, binutils, POSIX threads and unnamed semaphores. FTLC builds the static library and programs. GCC builds the shared library. Use `make CC=gcc` to select GCC throughout.

```sh
make -j
make test
./build/cl48 -c 2 -q hifi -b 32 --stats < in-48000.f32le > out-44100.f32le
```

The command streams interleaved, little-endian float32 PCM. Standard output contains only samples. It processes every short read immediately and preserves partial frames across reads. The default read limit is 128 frames. Use `-b 1` to bound the input read to one frame at the cost of more system calls. A pipe can block on its source or sink. Embed the library in a host audio callback for direct control of latency.

To convert an existing 48 kHz stereo WAV using FFmpeg for decoding and encoding, keep the input at its native rate. The second command declares the rate of the converted raw input.

```sh
ffmpeg -v error -i in-48000-stereo.wav -f f32le -acodec pcm_f32le - |
  ./build/cl48 -c 2 -q hifi |
  ffmpeg -v error -f f32le -ar 44100 -ac 2 -i - -c:a pcm_f32le out-44100.wav
```

For wider streams with cores reserved for the converter, an example is

```sh
./build/cl48 -c 8 -t 2 --spin -q hifi -b 128 --stats < in-8ch.f32le > out-8ch.f32le
```

Use `--tail` only when ending a nonempty stream and retaining the entire FIR decay. It submits an extra T−1 zero frames and extends the duration. Ordinary EOF preserves the clocked duration and omits the decay beyond it. There is no automatic delay compensation, clipping or dither. Leave headroom before integer encoding.

## C integration

```c
#include "cl48.h"

/* On the control thread, before audio starts. Check for NULL. */
cl48 *start_stereo(void) {
    return cl48_create(2, 1, CL48_HIFI, 0);
}

/* The caller owns 2*n finite float samples. On success, send only the
   first 2*m samples to the 44.1 kHz sink before refilling the buffer. */
size_t render(cl48 *state, float *io, size_t n) {
    return cl48_interleaved(state, io, n);
}

/* When callbacks have stopped. */
void stop_stereo(cl48 *state) {
    cl48_destroy(state);
}
```

Link with `ftlc -O3 -Iinclude host.c build/libcl48.a -pthread -lm` from this directory. For GCC, rebuild and link with GCC as described in the [embedding guide](README.md#embed-in-a-host). The public contract and flags are in [include/cl48.h](include/cl48.h).

- A return of `CL48_ERROR` signals an invalid request. Zero is valid. For example, at a one-frame cadence 13 calls per period will produce no output. Use `cl48_predict(s,n)` to reserve downstream space without advancing.
- For planar input call `cl48_planar(s,planes,n)` with pairwise disjoint, writable planes of n samples each. Both APIs leave the suffix from m to n untouched. Layout may change between calls. One caller owns each instance at any time, including during reset and statistics reads.
- The first output is at time zero with zero-filled past history. To restart after a seek use `cl48_reset`. Do not reset at block boundaries. Independent streams need independent states.
- Choose `CL48_FAST`, `CL48_HIFI` or `CL48_LINEAR` at startup. The last option has nearly constant 1.50 ms filter delay. The two low-delay options have frequency-dependent phase.
- The channel count and rate ratio are fixed. The host supplies the clock. For two free-running devices the host must additionally handle oscillator drift and variable sink demand. For a fixed-size sink, carry residual frames in a bounded host FIFO and include its fill in the latency budget.
- Keep floating-point rounding and denormal modes consistent across creation and processing. On x86-64, `CL48_FTZ` enables DAZ and FTZ for subnormal values during conversion and restores the caller's control register afterwards. Normalized finite input is expected. Use the same kernel when comparing bit patterns.

## Scheduling and storage

For a tile of n frames, r starts at zero and stays in 0…159. All divisions below round down. Only r and the channel histories persist as signal state.

```text
m     = (147*n + 159 - r) / 160
tick  = r + 160*j                     0 <= j < m
i, p  = tick / 147, tick % 147
y[j]  = sum(h[p,k] * x[i-k], k = 0 .. T-1)
rNext = r + 160*m - 147*n
```

Each output uses one phase and the current or earlier input samples. The generated tables store taps in reverse order so each dot product reads a contiguous chronological window. The library performs no explicit zero insertion, high-rate intermediate convolution or output staging in single-thread mode. Successive outputs advance by one or two input frames. A full 160-input period yields exactly 147 outputs. Across any partition of N inputs the output length is ceil(147N/160).

The stream allocates one 64-byte-aligned slab during creation. Each channel has a contiguous T−1 frame history followed by space for at most 512 new samples. The whole tile is captured before the first output write. Since m ≤ n, output compaction cannot reach any unconsumed tile. A short block uses exactly its own length. A `memmove` retains just the final history. The prefix of the original caller storage is the output. This is in-place conversion with a bounded input snapshot and real copies.

The three coefficient banks together occupy 206,976 bytes of read-only data, shared across instances. The active 144-tap table is 84,672 bytes. On the measured ABI, the single-thread HiFi slab is 128 + 2,624 × channels bytes. Use `cl48_bytes` for the actual slab size including any worker storage. Thread stacks, caller storage and static coefficients are separate. Prime the chosen path before a live show and reset once afterwards. Prefaulting and scheduling policy belong to the audio host.

## Multicore choices

1. **One callback, one stream.** Set `threads` to the total CPU count including the caller. Helpers are created once. They normally sleep on semaphores. `CL48_SPIN` keeps them polling and removes semaphore posts from the processing path. This spends an entire logical CPU per idle helper. Provide dedicated CPUs if using it. Small tiles run entirely on the caller when the number of tap products is below 8,192 per configured thread in polling mode or 65,536 in sleeping mode.
2. **Independent channel groups.** A graph that already owns its cores can give each one a fixed disjoint set of planes and a single-thread state. Feed identical block lengths to all groups. [bench/lanes.c](bench/lanes.c) demonstrates this with persistent threads, local buffers and a shared start. This path scales well when downstream consumers can also run independently. A downstream mixer or single device must synchronize the groups, adding a cost the lanes benchmark excludes.

The one-callback implementation partitions the flattened channel-major output range and gives the caller a little more work to cover handoff overhead. A helper receives only the required FIR windows in its own slot. It never accesses the caller's samples or mutable stream history. Release/acquire transitions publish work and completion. Only results offered in the current tile can be collected.

The caller processes its own range and any skipped offers first. If a result is late, the caller computes up to 64 more samples on each unsuccessful check and uses any completed suffix. Every such check advances output. There is no loop waiting for another core. An old result can be discarded after a reset. Shutdown joins all helpers outside the callback. The single-thread and polling paths issue no explicit I/O or semaphore calls in processing. OS scheduling and page faults can still delay execution.

On x86-64 the build contains scalar, AVX2/FMA and AVX-512F/FMA functions. Automatic dispatch selects supported instructions at startup, with an AVX2 preference for Zen 4 on GCC 13+ based on this host's measurements. Other architectures use scalar C. Request a specific kernel using one of `CL48_SCALAR`, `CL48_AVX2`, `CL48_AVX512`. An unsupported request returns NULL. The paired kernel reuses each coefficient row across adjacent channels.

## Verification and reproduction

The native suite uses C, GNU ld wrapping and coreutils. The model checks use Lean 4.24.0. The coefficient tables are checked in and hashed during verification.

```sh
make test                  # Native streaming, forced worker stalls, PCM framing
make lifetime              # Resource tracking and injected initialization failures
make check                 # Also checks Lean, coefficient integrity and audio response
make sanitize              # AddressSanitizer and UndefinedBehaviorSanitizer
make tsan                  # ThreadSanitizer
make hour                  # One simulated hour, two schedules, every sample
make build/bench build/lanes
./build/bench > burst.csv
./build/bench --paced > paced.csv
./build/bench --dedicated > dedicated.csv
./build/lanes > lanes.csv
```

[proof/Stream.lean](proof/Stream.lean) proves the rational cursor and counts, causal window and vector bounds, in-place prefix and unchanged suffix, partition coverage, helper capacity and equivalence to a whole-stream reference under arbitrary call and tile partitions. The kernel is an abstract deterministic function. The model assumes valid storage, snapshot semantics and correct synchronization. The C compiler, floating-point arithmetic, actual concurrency, spectral response and timing remain empirical or trusted.

The [native signal tests](tests/quality.c) exercise the production C ABI and compare its behavior with independent double-precision calculations. Run `make quality` for the fixed-rate tests. The [historical scripts](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones/audio/) document how the tables and reports were originally generated.
