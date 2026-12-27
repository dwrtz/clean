# CLean M13 · How long should a worker wait for a batch?

**A deadline made batching useful across a wider range of arrival rates. No setting reliably delivered a 50 µs request p99 on this host.** The compiled C dispatcher now takes a size cap and an age limit. Lean checks the decision function extracted from its C source and the way batches partition an owner's request queue.

The most useful starting point for another benchmark is a cap of 64 and a 5 µs age limit. At one million evenly spaced requests per second, this policy usually issued about three requests per call. At 32 million, it issued 64. The same executable did both without a throughput estimate, background thread or runtime tuning.

## What changed for a caller

The worker presents a contiguous prefix of requests that have already arrived. It performs one synchronous batch when the cap is reached, the oldest request is due or the owner is draining. Otherwise it returns a delay. On the next arrival or timer wakeup, the owner polls again with the **original** head timestamp. The deadline cannot slide forward as new requests arrive.

For example, if the first request arrives at 10 µs and the age limit is 5 µs, a second request at 13 µs leaves 2 µs to wait. At 15 µs the worker should issue both, even if no further request arrives. If the worker resumes at 24 µs, it issues immediately. That first request has already waited 14 µs. The age limit sets a scheduling decision, while a completion guarantee would also require bounds on the worker and the map.

## Results from two sweeps

The benchmark generated timestamps before running the map. A delayed worker accumulated a backlog while new arrivals continued on schedule. Each request's measured latency ran from its scheduled arrival to the return of the call containing it, including the wait to form a batch. Both workers shared one 16-shard map. The request mix was approximately 80% reads and 20% updates.

Each pair below is the initial run / replication. Times are medians of nine trial p99s in microseconds. A policy marked 64/5 accepts up to 64 requests and waits at most 5 µs by policy. Fixed 64 always waits for all 64.

| Uniform requests/s | Direct scalar | Fixed 64 | Adaptive 64/5 | Mean batch size for 64/5, median across trials |
|---|---:|---:|---:|---:|
| 1 million | 36.84 / 65.13 | 132.82 / 134.34 | **29.72 / 34.85** | 3.11 / 3.14 |
| 4 million | 29.12 / 24.84 | 68.68 / 75.67 | **23.95 / 21.62** | 11.32 / 11.36 |
| 32 million | 3,570.69 / 4,146.50 | 45.23 / 921.79 | **58.79 / 76.67** | 64.00 / 64.00 |

**At low load, waiting for 64 has a predictable cost.** At 1 million requests/s split evenly across two workers, arrivals are 2 µs apart in each queue. The oldest request waits at least 126 µs just to collect the other 63. The age trigger avoids this delay.

**At high load, the biggest gain was avoiding backlog.** At 32 million requests/s, direct calls left 46.28% / 55.55% unfinished at the end of the arrival window. Adaptive 64/5 left 0.10% / 0.24%. All unfinished requests were subsequently drained, checked and included in the latency measurements. At this load a full group arrives in 3.94 µs, so the 5 µs timer never wins. Differences from fixed 64 here cannot be attributed to earlier timer expiry.

**A good median can hide an unacceptable tail.** At 4 million requests/s the second 64/5 sweep had a median trial p99 of 21.62 µs. Its worst trial p99 reached 4,198.06 µs. Across all nine trials 10.74% of requests took longer than 50 µs.

## Which loads qualified?

I used a 50 µs p99 target and required at least 99% of requests to be complete at the end of the arrival window. A configuration qualified if it passed both tests in at least eight of nine trials in each experiment. None of the 270 configurations qualified. Even dropping the backlog criterion left the 50 µs column empty.

The interactive explorer lets you change the target. Each cell below is the highest **tested** offered load passing the same repeatability and backlog checks, in millions of requests per second. The looser budgets are exploratory. Lower loads did not always pass, so these values do not establish a continuous capacity range.

| Arrival pattern | 50 µs | 100 µs | 250 µs |
|---|---:|---:|---:|
| Evenly spaced, uniform keys | None | 1 | 24 |
| Evenly spaced, about 90% on one key | None | 12 | 24 |
| Bursts of 64, uniform keys | None | 4 | 32 |

For the 250 µs uniform result, caps of 64 with a 1 µs or 20 µs age limit each passed at 24 million requests/s. With bursts of 64 the cap always fires. Comparing the different age settings on these bursts helps expose run-to-run variability.

## Longer trials and the clock control

At 1 million uniform requests/s, only the cap of 16 with a 5 µs limit kept the fraction above 50 µs under 1% when pooling each short sweep separately. We selected it after examining the results, then ran two new experiments with eight times longer arrival windows and 27 trials per method.

| Method | Fraction above 50 µs, pooled | Passing trials out of 27 |
|---|---:|---:|
| Direct scalar | 3.22% / 3.34% | 9 / 9 |
| 16/5 | 2.43% / 3.28% | 15 / 10 |
| 64/5 | 2.29% / 3.54% | 10 / 10 |

The early result did not hold up. A separate executable repeated those arrival times and immediately sampled the completion clock without performing any map or batching work. **The clock control missed the target in 15 of 27 trials.** Of its 3,538,944 scheduled events, 1.83% exceeded 50 µs. Its pooled p99 was 205.20 µs.

This control ran at a different time on the same shared host. It shows that misses can occur without the map. It cannot attribute specific delays to scheduling or be subtracted from application latency. The next useful measurement is the same open-loop test on reserved physical cores with scheduling traces, followed by a trial with the application's actual arrival pattern.

The archive contains 429,981,696 measured map requests in the two sweeps and 21,233,664 in the longer trials. The sweeps covered ten offered rates, three traffic patterns and nine methods. They used the same compiled binary, inputs and order seed. Workers busy-polled on two pinned virtual CPUs. The sample application uses sleeping timers and has no measured service target. Network transport, external producer queues and client-side reply delivery were outside the experiment.

## Verification and remaining trust

- **C policy.** A narrow frontend translates the typed Clang syntax tree of the decision function into Lean UInt64 operations. Dispatch.extracted_exact establishes equality with the mathematical specification across every 64-bit input, including saturated deadlines. The combined proof passed 122 named declaration audits, 26 added in M13.
- **Waiting.** A nonempty partial queue never requests a wait at or past its deadline. New arrivals cannot restart the timer. For a waiting prefix served on its scheduled wakeup with lateness bounded by J and service bounded by S, the response bound is age limit + J + S. This does not cover arbitrary prior backlog, starvation or lateness without a bound.
- **Queue and map.** The model issues a contiguous prefix with no repeated or missing ordinals. It constructs a way to finish a closed queue. For linked, admitted M12 schedules, every completed request gets the reply for its own operation. Linearizability remains per operation. A batch has no multi-key snapshot guarantee.
- **Cross-checks.** Compiled C and the executable Lean policy agreed on 73,104 inputs. Lean proved concrete disagreements for nine intentionally altered C policies after re-extraction. The release verifier separately rejected 30 modified packages. Both example builds and all 46 inherited unit tests passed.
- **Native testing.** Six builds reproduced a 273,408-request trace with 256 owners across 64 maps, including forced overlap, allocation failures and late timer polls. AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer runs passed. LeakSanitizer was disabled on this host.

The C frontend, compiler, ABI, native call wiring, owner queue discipline, mutexes, allocator and clock remain part of the trust boundary. The proof covers the extracted decision and the modeled composition. It does not certify the entire native program or a hardware latency bound.
