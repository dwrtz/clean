# Verified numerical optimization on Apple Silicon

The owner supplies a scalar C function, a mathematical description of
the reduction, storage rules and an independent test oracle. An agent
can propose a sequence of [edits](numeric/Plan.lean) without supplying
a new theorem for each combination. CLean checks the specific source
and the complete sequence. The deliverable is a standalone C header.

## Run it

Run these commands from a fresh checkout on arm64 macOS with Apple
Clang, Python 3.10 or later and the pinned Lean toolchain.

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make numeric-check
make numeric-replay
```

The first target tests integer rounding against native binary32 results,
legal compositions, refreshed-manifest mutations and archive tampering.
The second rechecks every proof, rebuilds native and sanitizer binaries,
regenerates the recorded workloads, compares checksums and rescores the
original samples. Use `python3 -B examples/numeric/results.py --check`
for archive checks without compiling the C and rechecking the proofs.
This still runs the Lean emitter to reconstruct candidate headers.
Run `python3 -B examples/numeric/objects.py` to compile just the six
selected headers, inspect undefined symbols with nm and check the
binary32 assembly for fused multiply-add instructions. This smoke test
covers the local compiler and flags only.

To run a new experiment, use a fresh directory. The driver prints an
automatically chosen directory if you omit `--out`.

```sh
make build/clean
python3 -B toolchain/numeric/opt.py examples/numeric/matrix --frozen \
    --out build/my-matrix --budget 360
python3 -B toolchain/numeric/opt.py examples/numeric/matrix --frozen \
    --replay build/my-matrix --pack build/matrix-archive
python3 -B toolchain/numeric/opt.py examples/numeric/matrix --frozen \
    --replay build/matrix-archive --reprove
```

Each `--plan` supplies one challenger in place of the default search.
These are complete examples of legal compositions.

```sh
python3 -B toolchain/numeric/opt.py examples/numeric/distances --frozen \
    --plan tile=32x16+pack+reg=8+neon --plan reg=4+pipe --budget 240
python3 -B toolchain/numeric/opt.py examples/numeric/tensor --frozen \
    --plan rows=1,0+reduce=4,3+tile=64x16+pack+reg=16+neon+pipe
```

To inspect an individual proof, enter its job directory and verify
the saved project with a new destination. The following example uses
the default matrix search.

```sh
root=$PWD
(cd build/my-matrix/combined && "$root/build/clean" verify input/run.clean review)
```

## Define a project

Start from [matrix](../examples/numeric/matrix) or
[FIR](../examples/numeric/fir). Keep the owner files under independent
review. The agent reads the scalar graph alone to choose schedules.

* `scalar.h` contains one canonical `compute` function. Number dimensions
  consecutively in scalar loop order. First loop over the output axes,
  then reduce the remaining axes into a private scalar and store one
  row-major output. The parser reads the starting C and checks the entire
  header against the canonical rendering. Extra statements, hidden writes
  and unrecognized syntax fail closed.
* `Goal.lean` defines `requested : CLean.Numeric.Spec`. Its fields are
  arithmetic, outer output axes, final output axis, outer reduction axes,
  final reduction axis and two input address maps. Each address is a
  sum of terms `⟨axis, stride, reverse⟩`. Zero denotes unit stride.
  Positive n selects `s[n-1]`. Reversal uses `d[axis]-1-index`.
  Omitting a dimension broadcasts the value along that axis. Multiple
  terms can contribute to one subscript, as in a sliding window.
* `shape.h` gives the evaluator the rank, number of output axes,
  precision, input lengths and strides, including test padding.
  `oracle.h` computes expected outputs independently. Supply three
  or more meaningful shape families for a transfer study.
* `suite.json` maps shape names to input byte counts. The default
  [generator](numeric/data.py) interprets `MxNxK` with decimal extents
  separated by lowercase x. Each input starts with one little-endian
  uint16 per axis, followed by the two dense arrays in order. A project
  may override `data.py` and must preserve the same harness encoding.
  The included harness supports ranks 2 through 6, nonempty timed
  dimensions up to 512 and up to 64 MiB of input. Empty dimensions,
  padded strides and a reduction of length 65,536 are tested separately.
  The generic rectangular proof has no fixed rank.

The five pointers to dimensions, strides, inputs and the result describe
separate live objects. Provide a `d` array of length rank, an `s` array of
length twice the rank, two initialized input spans, and a writable
contiguous result. All pointers must be suitably aligned and the result
must be disjoint from the inputs and metadata. No concurrent mutation is
allowed. The proof assumes 64-bit size_t, each extent below 2³⁰, fewer
than 2⁶⁰ result elements, and at most 65,536 reduction terms per result.
Each input must contain element zero through the maximum address, the
sum of `(extent-1) × stride` for all terms, with subtraction saturated
at zero. The maximum must be below 2⁶⁰. Empty problems need no reads
from either data array. A zero-length reduction returns positive zero.
The caller owns these storage preconditions. The kernel adds no runtime
proof checks.

## Dependence analysis and scheduling

The [domain](numeric/Domain.lean) and [trace](numeric/Trace.lean) model
immutable input loads and a dense, private reduction for each output.
CLean checks a permutation of physical output addresses on every pass.
It checks each read against the input's maximum address. All independent
cells can be interleaved. Partial reductions on the same cell must
respect the arithmetic contract.

| Edit | Effect and proof obligation |
|---|---|
| `rows=1,0` | Permute the outer output axes. The innermost output axis stays contiguous. |
| `reduce=4,3` | Permute outer reduction axes only when the reduction commutes. |
| `tile=64x32` | Strip-mine columns and depth. Move the depth strip outside the row loops and store partial sums between strips. |
| `pack` | Copy one right-operand panel to a local array. A dependence on any inner row index forbids this hoist. |
| `reg=16` | Hold up to 16 independent output accumulators. Each full block must fit inside the current tile. |
| `neon` | Use eight unsigned bytes or four binary32 elements per vector. Require contiguous or broadcast reads unless a panel provides contiguous storage. |
| `pipe` | Fill once, issue one next load before the current update and drain once. A partial width uses scalar cleanup. |

Tiles are bounded by 256 columns, 128 reduction steps and 4,096 panel
elements. A register group must divide the tile width. Every intermediate
plan is checked, so an invalid edit followed by its inverse is rejected.
The [composition proof](numeric/Meaning.lean) relates ordered or permuted
input pairs for each output across the chain. The [C emitter](numeric/Emit.lean)
uses the same plan for loop bounds, vector operations and buffer rotation.
The C compiler decides the final register allocation and instruction
order. The checker does not guarantee an absence of spills.

## Arithmetic contracts

**Exact unsigned reductions.** `dot` sums products of unsigned bytes.
`squared` sums squared differences. Each term is at most 65,025. The
[proof](numeric/Meaning.lean) bounds every prefix, including after
interchange, below 2³². NEON widens before addition. Input differences
fit in a signed 32-bit temporary. The previous uint64 matrix example
has a separate contract and remains replayable.

**Reproducible binary32.** Multiply and add round separately to nearest
with ties to even, under gradual underflow. Supply finite operands and
require all rounded intermediate products and sums to stay finite. Disable
floating point traps, contraction, reassociation and flush-to-zero.
Only output bits are observable. The contract excludes exception status
and timing. The harness checks the rounding mode and the arm64 flush
controls. The proof preserves the ordered list of operations for each
output for any deterministic scalar multiply/add implementation. That
property includes signed zero under the shared target semantics.

[Rounding.lean](numeric/Rounding.lean) also models the numerical values
as dyadic integers. Inputs use units of 2⁻¹⁴⁹ and products use 2⁻²⁹⁸.
It proves ties to even, a half-spacing error bound for each rounding, and
an absolute error bound against the exact sum of products. The final bound
is the sum of half the spacings at each product and each addition. It
remains valid under cancellation. It gives no small relative error
guarantee near zero. The native [rounding test](numeric/test_round.py)
uses separate integer arithmetic and compares scalar and NEON bit patterns.
It also deliberately fuses the update for `-1 + (1 + 2⁻²³) × (1 − 2⁻²³)`.
The fused lanes return −2⁻⁴⁶ while the strict kernel returns positive zero.
No relaxed reassociation or fused multiply-add is authorized.

## Verification and measurement boundary

`clean verify` checks the [owner-derived proposition](numeric/Contract.lean)
over the captured scalar and proposed C strings, using the normal axiom
audit. A header must match its full Lean rendering. The supported C
grammar and its correspondence to the semantic model, the NEON intrinsic
and binary32 semantics, compiler, headers, ABI, linker, hardware and
unchecked callers remain trusted. This is a source verification result.
It does not establish the behavior of arbitrary C or linked instructions.

The numerical adapter registers with the existing scheduling runner.
The [freeze](numeric/frozen.json) pins the optimizer, emitter, proof
library, generator, native harness, previous scheduling driver and
scoring code. The evaluator binds source, flags, proof snapshots, logs,
artifacts, timing rows and the frozen challenger. Only run reviewed code.
The driver executes C, Python and Lean locally. Digests require a trusted
archive and are not authentication against wholesale replacement.

The [evaluation plan](../examples/numeric/PLAN.md) separates screening
from fresh confirmation. The runner records a timing vote. The archived
study additionally enforces the CPU preflight in `decision.json`.
The [results](../examples/numeric/RESULTS.md) link the selected headers.
A selection applies to the example and measured target. It does not
rewrite production callers or the owner's scalar baseline.
