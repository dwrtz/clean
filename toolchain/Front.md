# Host parser checks

The self project binds 36 expressions from [loops.c](loops.c), [proc.c](proc.c) and [bind.c](bind.c). The [loop](Loops.clean), [procedure](Proc.clean) and [binder](Bind.clean) manifests identify source positions, input types and constants. The [proof](FrontProof.lean) consumes the generated definitions. Each context digest covers the surrounding code and omits the selected expressions. This lets the contracts test a changed guard without changing a digest.

## Storage and termination

| Operation | Checked property |
| --- | --- |
| Append to a parser array | A guard admits exactly the zero-based indices below its declared capacity. The new count equals the old count plus one without wrapping. The remaining capacity decreases. |
| Allocate an expression node | Starting with no nodes, every admitted sequence of appends has a count equal to its length. A full arena rejects the next append. The vector and binding arenas hold 127 and 128 nodes respectively. |
| Visit an expression | The root limit is the used count. Each recursive visit has its parent's index as its new limit. Every visited index is below the initial limit, and every accepted chain has length at most that limit. This bounds stack depth even when a malformed tree is offered. |
| Look up a field, scalar or buffer | A successful lookup is in range. The procedure visitor checks the UInt64 field index against the widened field count before indexing. Operator tags are bounded by the 15-entry table. |
| Parse nested expressions and blocks | Each admitted descent computes the exact child depth and decreases the distance to the rejection threshold. Procedure blocks begin at depth one. Vector and procedure depths through 32 are admitted. Binding expression depths through 63 are admitted. |
| Match a token after whitespace | Given the cursor model and a boundary predicate, success requires matching every byte and strictly decreases the remaining length. A failed match, including a failed boundary check, leaves the post-whitespace position unchanged. |

The binding parser allocates casts after their operands. It stores indices for both casts and binary operations. The same strict descent check now covers both shapes. The procedure parser continues to use the shared arena walker.

## Literal conversion and expression types

For a decimal accumulator, the binder checks the digit first. The division-based guard then accepts exactly the multiply-adds that fit the chosen maximum. Vector indexing accepts precisely the decimal steps below 2³², using the scalar unit's checked 64-bit multiply-add.

The binding type checker and emitter share the extracted width choice. For every arithmetic expression tree in the model, the proof compares bottom-up C evaluation to the emitter's top-down operand requirements. Each operation keeps its own intermediate width, including a narrow product later widened by a cast or assignment. A separate result applies to comparisons at the common operand width.

These theorems assume the binding declarations and reviewed contexts, the CLean unsigned ABI, well-typed expressions and the stated cursor, append and visit semantics. The proof of width propagation assumes the arithmetic operators have the modeled unsigned behavior. The proofs do not derive the complete grammar, emitted byte streams or every memory operation from C semantics. The host binder remains trusted to extract the indicated expressions faithfully, including when checking itself.

## Reproduction

Run `sh toolchain/tests/front.sh` after bootstrap. It tests the final admitted and first rejected binding arena sizes, cast depths and 64-bit literals. It then weakens the vector capacity guard, removes the procedure depth increment, reverses width selection and changes the decimal divisor. All four modified sources still bind, and Lean rejects each.
