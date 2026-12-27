# CLean M13 · Dispatch by size or age

[Results](M13-RESULTS.md) · [Interactive load explorer](Dispatch-Lab.html) · [API](dispatch.h) · [C example](dispatch_example.c) · [Lean proof](evidence/dispatch/Checked.lean) · [Benchmark protocol](bench13/README.md)

M13 adds two ordinary C functions. A worker can ask how long to wait or issue one batch against the shared M12 map. The age limit controls **how long a ready queue may deliberately wait to fill**. The owner decides when to poll. A busy or descheduled worker, mutex wait or resize can still delay a reply.

## Run the example

On x86-64 Linux, from the extracted directory, run

```sh
sha256sum --quiet -c SHA256SUMS
gcc -I. -std=c17 -O3 -Wall -Wextra -Werror -pthread dispatch_example.c \
    runtime/dispatch.c runtime/batch.c projects/table/unit.c runtime/allocator.c \
    -o /tmp/clean-dispatch
/tmp/clean-dispatch
```

The [example](dispatch_example.c) uses a real monotonic clock and sleeps until an absolute wakeup or a scripted arrival. It issues groups of 4, 1, 2 and 2. It exercises a full batch, a quiet queue with no new arrivals, a second request joining an existing wait, then a partial drain. It checks all nine replies including a failed put and a miss. See [expected output](evidence/dispatch-demo.txt).

Alternatively, link the Clang objects checked by the verifier.

```sh
gcc -std=c17 -O3 -pthread dispatch_example.c evidence/dispatch/dispatch.o \
    evidence/dispatch/batch.o evidence/dispatch/unit.o evidence/dispatch/allocator.o \
    -o /tmp/clean-bound
/tmp/clean-bound
```

The batch translation unit includes the scalar wrapper. Omit cmap.o. There is no Lean runtime, background thread, per-request allocation or new mutex in the dispatcher. Table growth still allocates. The example blocks between events. The benchmark polls continuously to measure arrivals at microsecond intervals.

## Integration

```c
#include "dispatch.h"

CMPolicy policy = { .cap = 64, .age_ns = 5000 };
CMDecision d = cm_dispatch(map, requests + head, results + head,
                           tail - head, timestamps[head], now, policy, closing);
```

This fragment assumes a nonempty ready prefix. If the queue is empty, avoid evaluating an invalid head index. You can pass null arrays and timestamps of zero for an idle poll. The example policy illustrates the API. Select it against your workload.

Use one owner per queue. Multiple owners may access the same map. The owner maintains an ordered FIFO of requests, timestamps and separate result slots. Snapshot the contiguous arrived prefix, the original timestamp of its first request and the current time from one monotonic, nonwrapping nanosecond clock. Do not count future entries. More than 64 may be pending. Keep at least the first min(ready, cap) requests and output slots contiguous for the call. A ring that wraps must provide a contiguous view or copy the relevant prefix first.

The decision has three fields. The table lists the checks in priority order for valid buffers.

| Trigger | Condition | Owner action |
|---|---|---|
| CM_INVALID | Cap outside 1–64 | Correct the policy. No progress. |
| CM_IDLE | No ready requests | Await input or finish shutdown. |
| CM_INVALID | Head timestamp after now | Check the clock and FIFO. No progress. |
| CM_FULL | At least cap ready | Publish cap results and advance by cap. |
| CM_DRAIN | Closing with a partial batch | Publish every ready result and advance. |
| CM_AGE | Oldest has reached the deadline | Publish every ready result and advance. |
| CM_WAIT | Partial batch before deadline | Arm an absolute wakeup at now + delay_ns and also listen for new arrivals. |

- For a nonempty queue, a null map, input or output returns CM_INVALID. All invalid, idle and wait decisions have take zero. Only a wait has positive delay. Invalid calls leave outputs untouched.
- `cm_decide` returns the same policy choice without inspecting buffers or running the map. Its take is a proposal. `cm_dispatch` calls `cm_batch` synchronously. Its take is the number completed. Publish exactly that many results, checking each ok field. A missed lookup preserves its fallback value. A failed insert still occupies a completed slot. Advance by take even on individual failures.
- The effective deadline is min(oldest + age_ns, UINT64_MAX). Subtraction avoids overflow. A zero age consumes whatever is ready up to the cap. At equality the worker must dispatch. Re-read the clock after every wake and completion. New arrivals must not reset the oldest timestamp. Re-poll immediately when backlog remains.
- Only the owner may consume or mutate the selected storage during the call. Keep valid, aligned, disjoint buffers private until return. Any queue shared with producers requires its own synchronization, stable storage and overload policy. This API leaves ingress, admission, storage capacity, timer delivery and publication to its caller.
- Use the [M12 map contract](M12-README.md). Within a batch, same-shard order is stable and each reply lands in its own slot. Separate shards may interleave with other owners. There is no whole-batch transaction or snapshot. Stop admissions, drain every queue with closing set, join all users, then destroy the map exactly once. Disable cancellation and prevent nonlocal exits during calls.

## Reproduce the evidence

The reference host ran x86-64 Linux, Debian Clang 19.1.7 (3+b1), GCC 14.2, glibc, GNU binutils, Python 3.12 with its standard library and Lean 4.24.0 with Std. Set CLANG and LEAN to absolute executable paths when needed. Select Lean in the environment so temporary directories use the same version. The full run needs pthreads, CPU affinity on at least three CPUs, linker wrapping and Clang sanitizer runtimes.

```sh
python3 -B -u check13.py
python3 -B -u check13.py --full
```

The shorter check runs the inherited unit suite, rebuilds the complete proof chain from the C project, compares the [receipt](evidence/dispatch/receipt.json) and all artifacts, and runs compiled C against Lean plus the semantic mutation tests. The full check also exercises both example builds, concurrency, fault injection, sanitizers, changed releases, benchmark smoke runs, the four map measurement archives, the clock control and the viewer. The [clean replay log](evidence/dispatch-replay.txt) records the run. The recorded experiment summaries are recomputed from archived observations. New wall-clock measurements will vary. See the [benchmark guide](bench13/README.md) for fresh runs. Use `python3 -B -u check12.py --full` for the separate historical M12 experiments.

```sh
python3 -B dispatch.py verify projects/table --out /tmp/clean-m13-new
python3 -B dispatch.py replay projects/table --out evidence/dispatch
python3 -B dispatch.py emit projects/table > /tmp/M13.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M13.lean
```

Use a fresh destination for verify. Replay expects byte identity with the selected build, including the toolchain. The standalone M13-Dispatch.lean is identical to the assembled proof and accepts the same Lean flags. The file contains 122 named axiom checks, 26 new in M13. The only allowed axioms are propext, Quot.sound and Classical.choice. The source and verifier pins fix the reviewed release. A changed authority requires separate review.

## What connects the C and Lean code

| Code | Guarantee or boundary |
|---|---|
| [C decision](runtime/dispatch.c) and [extractor](core/dispatch_extract.py) | A narrow frontend translates the typed Clang AST for the value-only function decide. It handles the particular unsigned fields, comparisons, guards, locals, subtraction and compound returns. Unsupported expressions are rejected. It emits [UInt64 logic](evidence/dispatch/Extracted.lean). |
| [DispatchPolicy](core/DispatchPolicy.lean) | The generated definition matches wordPoll by definitional equality. Dispatch.extracted_exact proves equality to a natural-number rule for all input words and both drain values. The timer is bounded, stable under arrival and due at equality. |
| [DispatchQueue](core/DispatchQueue.lean) | Per-owner traces count arrivals and consumed slots. A successful issue uses the policy-selected prefix with a fresh batch ID. A wait does not move the cursor. The emitted ordinals form exactly the prefix already issued, including for identical requests. Closing a finite queue takes at most its initial backlog in positive calls. |
| [DispatchCertificate](core/DispatchCertificate.lean) | An explicit construction supplies a linked M12 input and legal schedule. For any linked, admitted schedule with the owner's calls complete, Dispatch.verified gives individual linearizability, exact per-slot responses via M9 executions and quiescent retirement. Other owners can have pending calls. Dispatch.closed_service constructs a completed execution for a finite closed queue. |
| [Differential tests](tests/dispatch_compare.py) | Boundary values and random inputs exercise the compiled object and executable Lean spec. Separate unpinned re-extraction demonstrates concrete semantic differences for nine edited C functions in Lean. |
| [Native tests](tests/dispatch_stress.c) | Overlapping owners, queue backlogs, growth, allocation failures, key zero, time limits, late wakeups, result boundaries and shutdown. The [integrity tests](tests/dispatch_mutations.py) check that edited artifacts cannot silently reuse a receipt. |

**Trust boundary.** The Clang frontend and translation, C ABI and compilers, system clock, pthreads and allocator remain trusted. The outer C pointer checks and call wiring, the caller's queue protocol and the M11/M12 native adapters are pinned or tested where supplied. They are not derived from an end-to-end C or machine-code semantics. The latency theorem applies to a prefix that actually receives a wait decision. It assumes bounded wakeup lateness and service time. It cannot bound an existing stall before the first poll. Existence of a completed schedule does not establish scheduler fairness.
