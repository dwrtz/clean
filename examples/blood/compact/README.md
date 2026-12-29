# Compact five-byte NEON counts

## Experiment fixed before timing

The Apple M4 branch starts at `465af63`. Its production cgrep source
and executable are identical to those in the [earlier adaptive
experiment](../adaptive/README.md) at `7f595fd`. The unfiltered
[five-byte loop](../five_neon.h) remains the separate kernel control.
The [reference](../ShortSpec.lean), [permitted inputs](../FiveSpec.lean),
[workload generator](../adaptive/test.c), [timer](../../../toolchain/simd/bench.h)
and [process protocol](../adaptive/process.py) are unchanged.

The earlier challenger lost 2.05% on 132–163 byte inputs. The new C
routes samples shorter than 513 bytes directly to the dense loop.
It keeps the 512-start sampler, original thresholds and filtered
callees on longer inputs. The dense loop now packs eight groups of
eight flags into a single 64-bit lane and ends its scalar suffix
at the last legal match start. The four [proposals](optimize.json)
vary shifted probe order and whether the scalar loop checks the first
byte before reading the rest. The first key byte always uses the
unshifted vector in the block loop.

* Screen the control and four proposals on the same six workloads
  with five rounds each. Select the verified proposal with the lowest
  sum of workload medians. Freeze the executable before generating
  sixteen fresh pairs per workload.
* Compare that one verified CLI with the previous production CLI on
  twelve fresh alternating pairs each of sparse, frequent and
  endpoint-collision files. Use `--strict-fast -j1 -c ERROR`, drained
  pipes, independent rg parity and a new process for every launch.
* Each stage requires ≥1.02× by ratio of sums of medians, at least
  70% paired wins and no single median regression. Both stages must
  approve. Keep production after either veto, a proof failure of
  the finalist or incomplete evidence. Neither confirmation may be
  used for candidate selection. The Blood suites have no vote.

## What is proved

[CompactSource](../CompactSource.lean) adds a closed grammar to the
[public verifier recipe](../compact.clean). It reuses the existing
probe semantics, line-count proof and adaptive selection relation.
The [proof](../CompactProof.lean) equates the three levels of NEON
pairwise addition to the ordered 64-bit pack. It then reduces the
new block transition to the verified five-byte transition. All
shifted reads, counters and termination are checked. The one
intentional wrapping operation is unsigned subtraction with borrow.

The final four bytes may include LF. With no legal start left, an
incoming hit contributes exactly once, either at the first LF or
at EOF. This holds for empty inputs, fewer than five bytes, a final
hit crossing a vector boundary and any pattern of trailing LFs.
Both scalar comparison strategies implement the same byte predicate.

The exact scoped macro binds the dense dispatches to `five_compact`.
The proof still checks all four original headers, including unreachable
callees. As in the [earlier experiment](../adaptive/README.md), this is
a source proof. The restricted C and intrinsic semantics, little-endian
AArch64 ABI, preprocessor and include environment, compiler, linker,
input storage and CLI choice of the permitted domain remain trusted.
Linked instructions are outside the theorem. Lean runs at build time.
