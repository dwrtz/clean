# Numerical accuracy of the vector example

The [vector project](../examples/vector/project.clean) checks the actual
[AXPY loop](../examples/vector/vector.h) against a model with two separate
rounding steps. For any active lane with finite inputs of magnitude at
most one, the product and the sum both stay finite. The absolute error
relative to the exact value of `y + alpha * x` is at most
**3 × 2⁻²⁵** (about 8.94 × 10⁻⁸). This includes cancellation and gradual
underflow. The bound applies to every positive batch width in the loop
semantics, including a short final batch.

To replay from the repository root, choose an unused output directory.

~~~sh
make
./build/clean verify examples/vector/project.clean build/rounding-review
sh toolchain/tests/numeric.sh
~~~

The project checks the original header, the generated kernel and the
user contract before auditing [RoundProof.lean](../examples/vector/RoundProof.lean).
The test script also checks [bit pattern cases](tests/RoundingCases.lean),
builds and runs a C harness and verifies rejection of altered kernels.
The harness and the Lean tests include an expression that distinguishes
a rounded product followed by addition from a fused multiply-add.

## The model

[Rounding.lean](verify/Rounding.lean) instantiates the operations in
[LoopNumeric.lean](verify/LoopNumeric.lean). It uses exact integers throughout.

- `decode` reads a raw binary32 word. A value encoded by the integer
  `x` denotes the real number x × 2⁻¹⁴⁹. Both signed zeros denote zero.
  `decode_finite` checks the significand and exponent ranges.
- Exact intermediates use units of 2⁻²⁹⁸. Multiplication of the two
  integer encodings directly gives an intermediate. Addition and
  subtraction multiply their integer result by `scale = 2^149`.
- `round32` rounds the magnitude to 24 significant bits, maintaining
  the minimum subnormal spacing, then restores the sign. `nearest_finite`
  proves a successful result is at least as close as every finite
  alternative, including candidates from a neighboring exponent range.
  `tie_even` checks parity on an exact half step. `underflow` proves
  rounding to zero up to and including half the smallest subnormal.
- `finite_iff` proves that rounding succeeds exactly below the magnitude
  threshold `2^426 - 2^401` in intermediate units. The midpoint rounds
  out of the finite range. Overflow, NaNs and infinities use `none`
  and propagate through subsequent operations.

## Reading the postconditions

`Axpy.laneBound` connects `Arithmetic.cl_axpy_spec` to the error bound
for a single active lane. `Axpy.batchedBound` lifts the bound to the
batched execution, including in-place updates. Both quantify over finite
inputs with each exact intermediate below the overflow threshold.
The absolute error is at most half the spacing at the exact product
plus half the spacing at the sum of the original destination and the
rounded product. The `ulp` function measures both spacings in intermediate
units. There is no relative error hypothesis near zero.

`Axpy.unitBound` removes the two overflow preconditions for unit-bounded
inputs. The lemma `envelope` treats the exactly representable endpoints
separately. For the product in [−1, 1] the maximum rounding error is
2⁻²⁵. For the resulting sum in [−2, 2] it is 2⁻²⁴. Adding these errors
gives the stated bound, expressed as `3 * 2^273` intermediate units.

## Assumptions

The proof describes the [vector execution model](Vector.md). Applying it
to native code assumes the usual valid, disjoint buffers and a target with
binary32 storage, round-to-nearest ties-to-even at each operation and
gradual underflow. It assumes no fusion, reassociation, excess precision,
traps or observable changes in the floating-point environment. It makes
no claims about exception flags, sign of zero, NaN payloads or the
machine instructions chosen by the backend.
