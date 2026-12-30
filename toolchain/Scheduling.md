# Verified loop scheduling on Apple Silicon

A schedule is an implementation choice. The owner specifies values and
storage independently of the order in which the implementation computes
them. The [runner](schedule/tune.py) accepts both [byte scans](Scans.md)
and a [dense matrix product](../examples/schedules/product). Both go
through the public `clean verify` command, native differential tests,
ASan, UBSan, artifact grouping, screening and fresh confirmation.

## Reproduce

On Apple Silicon with Apple Clang, Python 3.10 or later and the pinned
Lean toolchain, start at the checkout root.

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make schedule-check
make schedule-replay
```

The first target exercises valid schedules and regenerates every manifest
for 20 rejected proposals. It also checks the load threshold and rejects
seven edits to archived evidence after refreshing the record digest.
The second target reconstructs the archived proposals,
rechecks proofs, rebuilds and tests native code, regenerates timed data,
checks output checksums and rescores the recorded timings. It never uses
replay timings to change the vote. To check archives without compilation,
run `python3 -B examples/schedules/report.py --check`.

To run a new search, use a new destination or omit `--out` to let the
runner create one. The deadline includes compilation and verification.
A timeout keeps the existing implementation and exits unsuccessfully.

```sh
make build/clean
python3 -B toolchain/schedule/tune.py examples/transfer/words \
    --incumbent examples/transfer/evidence/words/shared/kernel.h \
    --budget 240 --out build/words-schedules
python3 -B toolchain/schedule/tune.py examples/schedules/product \
    --kind product --budget 240 --out build/product-schedules
python3 -B toolchain/schedule/tune.py examples/schedules/product \
    --replay build/product-schedules --pack build/product-pack
python3 -B toolchain/schedule/tune.py examples/schedules/product \
    --replay build/product-pack --reprove
```

Use `--plan` once per challenger to replace the default proposals.
The incumbent is always included.

```sh
python3 -B toolchain/schedule/tune.py examples/transfer/lags \
    --plan 0,2,4,1,3,5+interleave --plan 2,1,0+pipeline --budget 300
python3 -B toolchain/schedule/tune.py examples/schedules/product \
    --kind product --plan ikj --plan kij --budget 120
```

## NEON scans

The [scan adapter](schedule/tiles.py) reads the scalar C, fuses its
outputs into a single unguarded vector pass and shares common
subexpressions. The baseline processes 16 bytes per iteration. Supply
`--incumbent` to require byte-for-byte agreement with an existing header.
This prevents accidentally timing a resynthesized baseline with different
arithmetic. The scan expression search and its frozen archives are unchanged.

* **Tiling and ordering.** Give a comma-separated permutation of zero-based
  vector slots, one to eight slots per tile. For example, `0,2,1,3`
  interchanges the two axes of a statically unrolled 2 × 2 tile. Addition,
  minimum and maximum permit arbitrary permutations. An initialized
  previous-byte dependency forces ascending order.
* **Interleaving.** With `+interleave`, issue one instruction across all
  slots before issuing the next instruction. Per-slot value registers
  are private. Each history register is shared by the ordered updates
  at its instruction. Interleaving works with nested delays.
* **Software pipelining.** With `+pipeline`, load the first complete
  tile, then fetch the next tile before computing the current tile.
  Rotate the load buffers and drain the final tile exactly once. This
  permits one tile of lookahead, with no speculative tail loads. Both
  implementations finish with ordinary vectors and scalar cleanup.

[Theorems](schedule/Tiles.lean) establish the permutation law, projections
of the issued events onto each stream and history register, register
values, bounds for each vector lane, prefix sums, positive progress,
loop guards, buffering and equality to the original reduction on every
length. The [Lean emitter](schedule/Kernel.lean) uses the same issue
order and rejects candidate bytes that differ from its rendering.
The proof model denotes immutable buffers by their read addresses.
Each input is a readable span of fewer than 2⁵⁶ bytes, with fully
initialized storage and a disjoint writable array of 64-bit answers.
The [scan contract](Scans.md) defines the byte operations, carry and
empty reductions. The three scheduling choices compose within this
grammar. Arbitrary writes, alias-dependent loops and early exits are
outside it.

## Runtime loop interchange

[Grid.lean](schedule/Grid.lean) models a rectangular loop nest as an
ordered list of points. With distinct axes and fixed extents independent
of enclosing indices, swapping adjacent axes permutes iterations.
Induction gives the result for any permutation and any number of axes.
An application still needs to prove its updates commute.

[Product.lean](schedule/Product.lean) instantiates this law for row-major
unsigned byte matrix multiplication with exact unsigned 64-bit outputs.
The [owner](../examples/schedules/product/Goal.lean) asks for a dot
product at each cell. The original `ijk` order scans down a column of
the right operand. Moving `j` innermost in `ikj` traverses one row of
that operand and one output row contiguously. The six permutations
accept runtime dimensions including zero. Every order initializes the
entire output once.

Each dimension is less than 2³⁰. Supply readable, initialized contiguous
arrays of `rows × inner` and `inner × cols` bytes and a disjoint writable
array of `rows × cols` aligned 64-bit words. No concurrent mutation is
permitted. Lean checks that all events are in bounds, row-major addresses
distinguish cells, the reset covers every destination, the projection of
each flat update gives the required cell contribution, and no prefix of
a reordered accumulation can overflow. These rules exclude floating
point reassociation, in-place products, triangular bounds and data-dependent
exits. The matrix adapter only accepts permutations of `ijk`. Interleaving
and pipelining are currently available on the scan adapter.

## Evidence and trust

The proof recipe pins the library, independent goal and scalar reference.
A submitted theorem must have the exact generated proposition over the
captured scalar and proposed C. Unsupported graphs or schedules fail
legality checks. Changing a load or loop guard outside the grammar
fails the C round trip even with refreshed hashes. The source grammar,
correspondence of the Lean printer to C and intrinsic semantics, compiler,
headers, ABI, 64-bit target, linker and unchecked callers remain trusted.
There is no linked-instruction proof. Clang and the CPU can reorder work
or eliminate a source-level scheduling difference. The production header
contains no proof code or evaluator.

Only run reviewed inputs. The local C, Python and Lean code runs with
the caller's privileges. The evaluator checks captured input, test,
proof, receipt and executable digests. It groups byte-identical binaries
before timing and retains each source's own proof status. A pack omits
executables and shared inputs. Replay reconstructs the sources from
this checkout. Hashes detect stale records and require a trusted archive.
They do not authenticate an entire archive replaced by an adversary.

The [plan](../examples/schedules/PLAN.md) specifies the fixed search
and promotion rule. The [report](../examples/schedules/RESULTS.md)
links the raw paired rows, proof costs and chosen headers. The runner's
`run.json` scores the timing rule. The experiment also requires at least
85% CPU idle in both intervals after the initial sample from
`top -l 3 -s 1 -n 0` before a measurement. The report checks those
samples in `load.txt` and binds their digest and the run digest in
`decision.json`. Use this final decision for deployment. A failed
preflight makes even a fast result diagnostic only. The samples describe
the start of each campaign. No CPU affinity or continuous isolation is
assumed. A decision selects an example header and leaves the existing
production callers alone. The original Blood challenge uses whole
processes and different workloads.
