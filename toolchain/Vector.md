# Checked arithmetic loops

Build and run from the repository root. The output directory must be new.

```sh
make
./build/clean build examples/vector/vector.h examples/vector/Vector.lean build/vector examples/vector/main.c
./build/vector/clean
```

The host receives the checked header through `-include`. It reuses its buffers
without allocation, copying, a runtime interpreter or an extra pass.

```c
#include <stdint.h>

/*@ vector; count n 65536; span x 1 1; span y 1 1; scalar alpha; */
static inline void cl_axpy(const float *restrict x, float *restrict y, float alpha, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        y[i] += alpha * x[i];
    }
}
```

## Writing a kernel

Start the file with the exact include above and use `vector;` on every
function in this header. Declare spans in pointer order, then scalars in
argument order. An optional `stride step 64;` after the count introduces a
runtime step parameter, passed **after** the count. See `cl_mix` for an example.

- The caller supplies `0 ≤ n ≤ limit` and, if present, `1 ≤ step ≤ strideLimit`.
  Each span declares an element spacing and a width. A call needs zero
  elements for zero count and otherwise `(n - 1) * spacing + width` live
  elements. The width must be positive and at most the minimum spacing.
- Pass disjoint, suitably aligned restricted pointers. Use one writable
  buffer and mark every other pointer `const`. Reads from the writable
  buffer are allowed. All cells read must be initialized.
- Use the same type throughout each function, either `float`, `uint32_t`
  or `uint64_t`. Scalar parameters supply coefficients. Byte arithmetic,
  literals, casts, calls and signed operations are outside this fragment.
- Write one indexed assignment using `=`, `+=`, `-=` or `*=`. Combine
  indexed reads and scalar parameters with `+`, `-`, `*` and parentheses.
  Indices have the form `i`, `i * step`, `i * 2u + 1u`, etc. Omit zero
  lanes and unit multipliers. The step must match the span. A plain
  destination `[i]` can also compact a wider input in place.
- Each function permits 16 spans and 16 scalars. The native parser bounds
  each expression to 127 nodes and 32 recursive descents. A header supports
  at most 32 kernels within the 16 KiB source limit.

## What Lean proves

`LoopNumeric.lean` checks the rendered header byte for byte and compares
tokens with the input, preserving compound operators. It rejects expression
trees inconsistent with C precedence, explicit parentheses and left
association. Every indexed read, including a compound update's implicit
load, is checked against the span and the sole destination. This reuses the
same bounds and separation proofs as the copy kernels in `Loop.lean`.

For calls satisfying the contract, `CLean.Vector.sound` proves an exact
unsigned loop counter on exit, termination, absence of unsigned index
wrap, in-bounds loads and stores, and a frame property for all untouched
cells. Each result equals evaluation of the indicated expression against
the **initial** heap, even though the loop executes on the changing heap.
`Vector.lean` supplies separate application theorems. Changing the AXPY
update to subtraction still passes bounds checks but fails that proof.

`Correct.vectorize` proves that any positive batch width preserves the
whole final heap if all lanes of each complete batch read the same
pre-batch snapshot and the remaining iterations execute sequentially.
`Checked.lane` covers both full batches and the final short tail, including
the case of zero complete batches. Batch scheduling uses mathematical
counts. The snapshot is a proof model. Generated C remains a plain loop
and does not copy the heap.

## Assumptions

The model uses 32-bit C unsigned indices and wrapping unsigned data
arithmetic. Floating-point results are parametric in the primitive
operations. Multiplication in AXPY feeds addition in that order.
`Ops` requires no associative or distributive laws. The build requests
`-ffp-contract=off` and the host checks an input where fusion would change
the result. Applying the model to binary32 assumes the chosen backend and
environment implement the intended rounding for each primitive operation,
without reassociation, excess precision, traps or observable floating-point
state. The [binary32 model](Rounding.md) instantiates these operations for the [vector example](../examples/vector/project.clean), with separate rounding steps, finite-range checks and absolute error bounds.

The caller remains responsible for the declared storage, lifetimes,
separation, absence of concurrent mutation and valid parameter ranges.
The backend decides whether to use SIMD. Translation checks compare
compiled inputs and outputs. The optional [SIMD proof](Machine.md) checks the four-lane specialization against the loop semantics. Other optimizer output, timing and general backend behavior remain outside that proof.
