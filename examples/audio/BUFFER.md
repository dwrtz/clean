# Preventing buffer faults

For the two recorded 32-frame callback schedules, use a **256-frame target and 1,024-frame ring**. The target represents 5.33 ms of nominal input queueing at 48 kHz. Capacity is the maximum backlog the ring can hold. Increasing it alone does not increase the target delay.

There are two ways to check a design. Use the exact rule to diagnose a recorded schedule. Use the conservative rule to size a queue from bounds on future arrivals and rate commands. No finite queue can guarantee uninterrupted audio if either endpoint can stop indefinitely.

## Check a recording

Run these commands from `examples/audio/`. The [budget tool](tools/budget.c) expects the `start_ns,endpoint` format produced by [dual_clock](tools/dual_clock.c), with 32 frames per callback.

```sh
make build/budget
./build/budget results/order.csv 256 1024
./build/budget results/order_1024.csv 256 1024
make budget
```

The last two arguments are target and capacity, in input frames. Exit status 0 means the entire replay after priming passed, 1 identifies the first queue fault, and 2 indicates an input, setup or accounting error. The tool runs the production controller and independently recomputes demand and phase from the actual integer steps. Replaying callback entry order serializes the calls. Timestamps identify the fault location, without recreating thread overlap.

| Recorded schedule | Callbacks | Initial fill | Largest deficit | Largest surplus | Smallest fill | Least free space |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [order.csv](results/order.csv) | 43,174 | 256 | 229 | 70 | 27 | 698 |
| [order_1024.csv](results/order_1024.csv) | 43,174 | 256 | 240 | 719 | 16 | 49 |

The same target with capacity 512 overflows on the second schedule at event 3,405. There are already 495 frames and the next 32 do not fit. At target 96 and capacity 256, the first recording underruns at event 18,865. Both failures run as negative controls in `make budget`.

The measurements describe these two replays. Changing the target can change the first playing callback and the entire sequence of PI commands. Rerun the tool for each candidate. The Lean proof is general. The trace files and native measurements are not themselves kernel-checked certificates.

## Exact rule for a fixed schedule

Start at the first playing pull with zero fractional phase, no pending discontinuity and **actual** fill B in a ring of capacity C. Let A count every input frame offered after that starting snapshot. D is cumulative input demand, measured in frames, with each block's fractional remainder carried into the next block. For blocks with output length m and integer step s, D equals the floor of the sum of m × s divided by U, where U = 147 × 2³² ticks per input frame.

Compute the two peaks over the entire schedule, clipping each at zero.

| Peak | When to measure | Frame count |
| --- | --- | --- |
| Deficit | At every pull, including that pull's demand | D − A |
| Surplus | At every push, including the new packet | A − D |

For serialized callbacks with valid packet sizes, [`Buffer.serial_iff`](proof/Buffer.lean) proves the following conditions are **necessary and sufficient** for the modeled admission checks to pass throughout the run.

- B ≥ peak deficit
- C ≥ B + peak surplus

Both inequalities allow equality. Queue occupancy follows B + A − D. At nominal rate two consecutive 32-frame pulls consume 34 and 35 input frames. Starting with 69 frames and no new input succeeds, while 68 fails. Starting with 69, pulling once and then pushing 93 fills a 128-frame queue exactly. Starting with 70 makes that push fail. The [native tests](tests/budget.c) exercise all four cases.

With lagging observations, add hidden arrivals to the deficit at each pull and hidden releases to the surplus at each push. The resulting bounds are sufficient under the visibility model in `Buffer.trace_safe`. The modeled hidden frames must come from the post-start history. The first playing snapshot and the event ordering must be consistent with the chosen starting state.

## Sizing before deployment

Choose a reference clock rate R in ticks per output frame. Nominal R is 160 × 2³². A known steady clock offset can instead be included in R. At each callback, p counts the output frames already requested since playback started. Write N(p) = floor(p × R / U). Supply bounds that hold at **every prefix**, including coalesced packets and delayed visibility.

| Bound | Required condition |
| --- | --- |
| M | Every pull requests at most M output frames. |
| L | Before each pull, arrivals visible since startup are at least N(p) − L. |
| H | After each offered packet, total arrivals since startup plus releases hidden from the producer are at most N(p) + H. |
| E | Cumulative input demand differs from N(p) by at most E frames, including after the final pull. |

[`Buffer.no_faults`](proof/Buffer.lean) gives the sufficient rule

```math
L + E + \lceil M R / U \rceil \le B \le C - H - E.
```

The lower bound reserves a complete pull even if capture arrives late. The upper bound leaves space for a capture burst when the consumer is behind. The reference can advance by at most ceil(M × R / U) during a pull. Applying these bounds at each event gives the exact guard inequalities above. Induction then keeps all subsequent events inside the queue.

**Startup matters.** A threshold T can be crossed by a burst. If at most P frames can arrive between the last below-target observation and the first playing observation, allow B anywhere from T through T + P − 1. `Buffer.priming` proves the reserve and capacity conditions for this whole interval. If the packet alignment is known, use a tighter upper bound on B. Round capacity up to a supported power of two and respect the [API limits](README.md#choosing-delay-and-capacity).

### One-second example

`Buffer.horizon_safe` derives E from a per-output step deviation of at most Δ ticks across at most F output frames. Choose E so F × Δ ≤ E × U. This accounts for changes of step without accumulating a rounding error per callback.

`Buffer.one_second` uses F = 44,100, the nominal reference, Δ = ceil(R / 1,000), M = 32, L = 64, H = 47 and E = 49. The reference block allowance is 35. With capacity 256 the sufficient initial fill interval is **148 through 160 frames**. The test sets target 148 and starts playback at exactly five packets of 32 frames, or 160. A sixth packet before the first playing pull would exceed that design envelope.

The native tests check the assumptions at each event with ±300 ppm clock offset, early and late deliveries, normal PI behavior, forced command saturation and a 32-bit counter wrap. The one-second result starts at zero phase. Reapplying it every second without re-establishing its initial conditions would be unsound. For continuous operation, establish uniform arrival and tracking bounds for every prefix. An instantaneous ppm limit alone allows cumulative drift to grow indefinitely.

## Proof boundary

Run `make audio-proof` from the repository root. The [project recipe](project.clean) assembles [the stream model](proof/Async.lean), seven expressions extracted from [the C source](src/async_stream.inc), [their finite-width proofs](proof/AudioBridge.lean) and [the schedule proofs](proof/Buffer.lean). It checks the actual unsigned comparisons, including a full packet at exact capacity, counter wrap and every partition of each admitted pull into tiles.

The model assumes valid calls and storage, a working single-producer/single-consumer protocol, an event order with the stated observations, and integer commands within the stated bounds. The proofs do not establish C11 memory ordering, a bound on scheduler delay, closed-loop tracking by the floating-point PI implementation or completion before device deadlines. A hardware deadline can be missed even with a healthy software queue. Keep the existing discontinuity detection and recovery path for violations of the timing contract.
