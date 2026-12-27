# Stateful procedures

Write inline C with named fields, indexed loads and stores, earlier procedure calls, branches and data-dependent loops. The caller supplies live storage. The procedure must have a total-correctness contract proved in Lean.

```sh
make
./build/clean build examples/procedure/state.h examples/procedure/State.lean build/fill examples/procedure/main.c
./build/fill/clean
make proc-test
```

The [example](../examples/procedure/state.h) fills a prefix in reverse. The code also illustrates an operation where a guard must protect a load from an empty buffer.

```c
#include <stdint.h>

struct cl_state {
    uint64_t left;
    uint64_t value;
    uint64_t *data;
};

static inline void cl_one(struct cl_state *s) {
    s->left = (s->left - 1ULL);
    s->data[s->left] = s->value;
}

static inline void cl_fill(struct cl_state *s) {
    while (s->left != 0ULL) {
        cl_one(s);
    }
}
```

## Proof obligations

[State.lean](../examples/procedure/State.lean) defines one contract per function. Each `cl_name_spec` must be a theorem of the form `CLean.Proc.Total Translation.program cl_name pre post`. The driver checks the top-level proposition, program and body references, so a reflexivity lemma or a conditional proof with an extra premise fails. The author chooses the precondition and postcondition. Put any assumptions on initial values or lengths in `pre`.

For every state satisfying `pre`, `Total` requires a finite execution reaching a state related to the initial state by `post`. The [execution rules](verify/Proc.lean) have no successful case for an out-of-bounds write or a failed operand evaluation. The determinism theorem makes the final state unique. Every subscript and guard comes with a definedness obligation, including the final false loop test.

| Rule | Use |
| --- | --- |
| `Runs.assign`, `Runs.store` | Prove evaluation and, for writes, the actual index bound. |
| `Runs.yes`, `Runs.no` | Prove the guard result and execute only the selected branch. |
| `Total.call` | Reuse a callee's precondition and postcondition after proving lookup in the same program yields its body. |
| `Total.thenDo` | Chain two contracts using the first postcondition to discharge the second precondition. |
| `Total.whileLoop` | Supply an invariant, a natural-valued rank, defined guard evaluation and a body proof preserving the invariant and strictly decreasing the rank. |
| `Total.unique` | Recover the unique result and postcondition from the contract. |

In `cl_fill` the rank is the remaining element count. The invariant describes **every cell** relative to the initial state. The interval from the current count to the original count has been filled. All other cells keep their original values. The proof calls `cl_one_spec` on each step and shows that unsigned subtraction cannot wrap. The final false guard implies a remaining count of zero. [BoundedFill.lean](../examples/procedure/BoundedFill.lean) uses the resulting contract from another [project module](Projects.md).

## Accepted C

- Start with the exact `#include <stdint.h>` line and LF. Define one `struct cl_state` with 1 to 64 named fields. Declare all `uint64_t` words before any `uint64_t *` spans.
- Define 1 to 32 functions with the signature shown above. Names begin with `cl_` and a nonempty suffix. Identifiers use lowercase ASCII letters, underscores and digits, begin with a letter and fit in 63 bytes.
- Data expressions are decimal `ULL` constants, word fields, indexed cells and fully parenthesized binary combinations with `+ - * & | ^`. Arithmetic wraps modulo 2⁶⁴. Comparisons in guards are `< <= > >= == !=`. There are no side effects in expressions.
- Statements are assignments, calls on `s` to earlier functions, `if` with both branches and `while`. All blocks require braces. Use fields for mutable state. The native parser bounds nesting at 32, each procedure at 128 statements, each expression tree at 512 nodes and the header at 16 KiB.
- The [C parser](proc.c) emits a structured term and canonical C. [Lean](verify/ProcSource.lean) independently checks source token boundaries, exact emitted bytes, field types, unique names, definition order and name-to-body bindings. The compiled header retains inline calls and has no runtime proof machinery.

## Caller obligations

The model uses unsigned 64-bit words and a separate indexed span per pointer field. `State.size` is logical metadata and occupies no space in the struct. The native caller must supply a valid initialized struct, live initialized spans of the specified sizes, proper alignment, and exclusive access throughout the call. Spans must be pairwise disjoint and separate from the struct. A zero-length span must never be dereferenced. There is no allocator, pointer arithmetic outside indexed spans, data race model or implicit alias analysis in this frontend.

Review the preconditions for reachability and the postconditions for strength. A false precondition still makes a contract vacuous. The C compiler, ABI and interpretation of the supported C operations remain part of the [trust boundary](README.md#trust-boundary).
