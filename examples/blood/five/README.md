# Five-byte literals on Apple Silicon

The existing short counter stops at four. This experiment adds a separate
[domain](../FiveSpec.lean) for exactly five nonzero ASCII bytes excluding
LF. It uses the original LF and EOF reference on an immutable text span
of fewer than 2⁶³ bytes, with no padding. It shares the scalar tail and
the little-endian AArch64 mask helper. See the [ABI and trust assumptions](../README.md#checked-short-literals).

## Decisions fixed before evaluation

1. The kernel control is the unfiltered 64-start NEON loop. Compare
   [endpoints](endpoints.h), [first byte](first.h) and [first two bytes](pair.h).
   They differ in the order of comparisons and the point where a zero
   result can skip the remaining work. Use the [project policy](optimize.json)
   and the standard optimizer. Test sparse hits, dense hits, endpoint
   collisions and partial blocks. A full KEEP retains the unfiltered
   control for the next comparison. An incomplete experiment blocks the
   next comparison. Each advanced header must have a successful proof.
2. The production incumbent at `d42712b` uses the general candidate
   visitor for five bytes. This path is outside the earlier short proof.
   Freeze the two CLI binaries before generating fresh files. Compare
   strict, single-worker `-c ERROR` with drained pipes and fresh processes.
   Generate 12 pairs each on sparse logs, frequent hits and endpoint
   collisions. Alternate which command goes first. Every output must
   agree with rg. Require at least 70% wins, a ratio of summed medians
   of at least 1.02 and no individual median regression. Keep the current
   CLI on failure or incomplete evidence. Only the five-byte count
   dispatch is eligible for this change.
3. The original, fixed Blood files are diagnostics. They were used for
   exploratory measurements. Neither they nor their timings enter either
   confirmation. Report the 20-process and 12-task suites separately.
