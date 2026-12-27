# CLean M18 · Delayed contiguous resizing

M18 brings back a flat array of key/value pairs and lets a shard postpone its next allocation. One writer holding the shard lock prepares a private table over many successful inserts. Readers stay on a single published generation during a lookup. The existing C API, contiguous memory layout, guard protocol and dispatcher still work without a Lean runtime.

**Use M15 for the general throughput baseline.** M18 is an optional provider for workloads that need short table publication calls and want to avoid reserving the next generation as soon as M16 does. With 16 shards, seven readers and 196,608 final keys, M18 used exactly M15’s 8,407,296 requested bytes after collection. Insert p99 improved by 36–37% over M17, yet M15 and M16 both had a lower p99. Very long writes still occurred. See the [results and limitations](RESULTS.md).

[Step through all three schedules](Delayed.html) · [Compare six builds](bench18/Performance.html) · [C source](runtime/delayed_map.c) · [Lean certificate](evidence/delayed/Checked.lean) · [Benchmark methodology](bench18/README.md)

## Build the example

From the extracted release root on x86-64 Linux, run

```sh
sha256sum --check --quiet SHA256SUMS
gcc -I. -std=c17 -O3 -pthread -Wall -Wextra -Werror \
    delayed_example.c runtime/delayed_map.c -o /tmp/clean-delayed
/tmp/clean-delayed
```

The [example](delayed_example.c) grows one shard to 1,024 keys. Slot 993 is empty when scanned. The writer inserts into that slot and overwrites it with 42. Both writes must reach the private generation. The example checks the value before and after publication, then demonstrates that an older guard keeps the retired root live while a newer guard can remain pinned across its reclamation.

To use the exact default object or run the existing queued client, use

```sh
gcc -I. -std=c17 -O3 -pthread delayed_example.c \
    evidence/delayed/delayed_map.o -o /tmp/clean-bound
/tmp/clean-bound
gcc -I. -std=c17 -O3 -pthread dispatch_example.c \
    evidence/delayed/delayed_map.o evidence/delayed/dispatch.o -o /tmp/clean-queue
/tmp/clean-queue
```

Include [delayed_map.h](delayed_map.h). Choose one provider and one profile per binary. To change the work budget, pass the compiler flag when building runtime/delayed_map.c or select the associated object. The names identify profiles only. Performance depends on the workload.

| Profile | Flag | Object in evidence/delayed | Cells initialized per step | Old slots scanned per step |
|---|---|---|---:|---:|
| Standard | Default | delayed_map.o | 64 | 16 |
| Fast | -DCM_PROFILE=1 | fast.o | 64 | 32 |
| Smooth | -DCM_PROFILE=2 | smooth.o | 32 | 16 |

The default is 64/16 because it kept the later reservation benefit in the 16-shard experiment and reduced p99 in every paired comparison against 64/32. The 32/16 variant produced similar p99 but held an extra 9.44 MB on that stream. The other providers are documented in [M15](M15-README.md), [M16](M16-README.md) and [M17](M17-README.md).

## Schedule and bounds

Let the current capacity be `c = 8q − 1`. The next capacity is `n = 16q − 1`. The first insertion creates 15 slots directly. Subsequent publications occur when the shard reaches `4q` distinct keys. For initialization budget I and scan budget S, define

- `A = ceil(n / I)`, the minimum number of fresh inserts needed to initialize the successor.
- `B = ceil(c / S)`, the minimum number needed to scan the old table.
- `copy_at = 4q − B` and `init_at = copy_at − A`, both counts before the fresh insertion.

The code uses small divisors of q to compute the same ceilings without constructing a potentially oversized successor. The counters come from the committed number of distinct keys. Overwrites, invalid keys and failed reservations cannot advance them.

| Pre-insertion count u | Action on a new key |
|---|---|
| u < init_at | Insert into the current generation. |
| u = init_at | Reserve the entire private successor. On failure return false before changing the current generation. On success insert into the current generation and initialize the first slice. |
| init_at < u < copy_at | Insert and initialize the next slice, starting at I × (u − init_at). |
| copy_at ≤ u < 4q − 1 | Update the current generation. Mirror the write if its slot lies behind the cursor. Scan up to S old slots beginning at S × (u − copy_at), reinserting occupied slots into the successor. |
| u = 4q − 1 | Transfer the remaining slots, insert the triggering key into the successor only, publish it, advance the epoch and mark the old root retired. |

An overwrite during copying also updates the successor if the slot was already scanned. Slots that still lie ahead of the cursor will be read later. An initializing or partially copied table is unreachable by readers. Each successful initialization phase covers exactly n cells and each transfer covers exactly c old slots. As many as S + 1 destination searches can arise from a scan and a mirrored key. A search can traverse a long collision cluster.

**Why start there?** When the two phases are disjoint and only fresh inserts count, starting one insertion later leaves too few steps to finish within the budgets. The theorem Inc.latest proves that bound. It assumes no background workers or extra help from overwrites. It makes no claim about optimal elapsed time, latency or memory for other algorithms.

For the [walkthrough](Delayed.html), c is 2,047 and n is 4,095. The default reserves on key 833 and begins copying on key 897. Profiles 1 and 2 reserve on keys 897 and 769 respectively. All publish on key 1,024. A pause after key 833 retains all 65,544 requested bytes of the default successor. Its storage is released on exclusive destruction or becomes the current table at publication.

## Caller contract

- Create a map with a power of two from 1 to 256 shards. Handle allocation or mutex initialization failure. Share the initialized handle with synchronization. Keys and values are 64-bit unsigned words. Key zero is invalid. There is no deletion, shrinking, reset or key-slot reuse.
- Use cm_get for one lookup or check cm_pin for success, perform a short group of cm_lookup calls, and release with cm_unpin exactly once. Guard ownership is exclusive. A lookup reads its own root, so the group has no snapshot guarantee. A miss preserves the caller’s initialized output. The automatic path has a 256-slot pin attempt and falls back to the shard lock.
- Check every cm_put result. A false result on allocation failure leaves committed mappings unchanged. Retrying can succeed. The entire successor must fit in one allocation. Each new key in a [batch](batch.h) has its own budget. Check individual results. Same-shard order is preserved with no cross-shard snapshot.
- Use cm_collect explicitly to reclaim eligible retired tables. A stalled guard can delay collection across shards. Collection never drops private work. Prevent cancellation and nonlocal exits through critical sections or guard lifetimes. Stop admissions, drain queues, join users and collectors, and release all guards before one exclusive cm_destroy.
- The requested-byte model charges 16,512 + 128 × shards for the map and 24 + 16 × capacity per generation, including the full private allocation. Allocator bookkeeping, rounding, resident pages, code and harness storage are outside the formula.

## Reproduce the checks

The release uses Lean 4.24.0 with Std, Python 3.12, Debian Clang 19.1.7 (3+b1), GCC 14.2, glibc 2.41, GNU binutils and pthreads on x86-64 Linux. If needed, set LEAN and CLANG to absolute executable paths. The replay checks versions and binary identities. Use matching tools in temporary directories. Full tests require GNU linker wrapping, sanitizer runtimes and at least two logical CPUs. Collecting new full performance measurements requires nine.

```sh
python3 -B -u check.py
python3 -B -u check.py --full
```

The default verifies the input pins, unit tests, compiler mutation checks, machine code comparison and M18 evidence. The full check adds C and Lean trace agreement, native stress tests, deliberate release tampering and the benchmark replays. It runs fresh smoke trials and reanalyzes stored measurements. It does not require the machine to reproduce observed speeds. See the [clean release log](evidence/delayed-replay.txt).

```sh
python3 -B delayed.py verify projects/table --out /tmp/clean-m18-fresh
python3 -B delayed.py replay projects/table --out evidence/delayed
python3 -B delayed.py emit projects/table > /tmp/M18.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M18.lean
```

Use a new output directory for verify. M18 regenerates M17’s source proof from the pinned ancestor chain and checks the exact digest. It retains the shared history and epoch proof, replaces the private resize transition and checks the resulting full M18 file with Lean. It rebuilds the worker with and without annotations, all three providers and the dispatcher. The previous segmented transition is available separately through check17.py. The [M18 receipt](evidence/delayed/receipt.json) identifies all inputs, flags, proof audits and artifacts.

## What the certificate covers

- The [typed extractor](core/delayed_extract.py) parses all three builds. It checks the changed initialization, transfer and writer functions structurally and compares 19 other function bodies with the M16 profile. It generates a single [schedule family](evidence/delayed/Schedule.lean).
- The [plan](core/DelayedPlan.lean) proves slice bounds and the deadline. The [state](core/DelayedState.lean) and [commit](core/DelayedCommit.lean) proofs maintain the private prefix under holes, collisions, overwrites and failure. The [certificate](core/DelayedCertificate.lean) projects the transition into the public history and guarded lifetime model.
- The [cost proofs](core/DelayedCosts.lean) cover arithmetic, latest admissible start, cumulative and total work, reservation timing, exact private-byte charges and independence from allocation grants outside reservation. The Lean file audits 265 declarations, with only propext, Classical.choice and Quot.sound permitted.
- The native suite checks the [instrumented traces](tests/delayed_cases.c), [stress scenarios](tests/delayed_stress.c), [compiled counterexamples](tests/delayed_extract.py), [artifact integrity](tests/delayed_mutations.py) and [guarded lookup bytes](tests/delayed_reader.py).

**Trust boundary.** The model assumes correct translation of accepted C and faithful correspondence of the native data structures, atomic events, allocator, locking, guard ownership and final quiescence. Clang, the ABI, pthreads, native adapters and compiler output remain trusted. The model establishes no arbitrary C safety guarantee, fairness property or fixed wall-clock deadline.
