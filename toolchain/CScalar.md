# Scalar C17 execution

[CScalar.lean](verify/CScalar.lean) adds static types and a partial
evaluator for CLean's pure scalar expression grammar. The ABI chooses
either `unsigned long` or `unsigned long long` for `uint64_t`. The
selected type and `unsigned long long` must have exactly 64 value bits.
On the `unsigned long long` ABI every unsigned operand has that rank.

Literals have the `ULL` suffix. A mixed pair of unsigned values converts
to the higher rank. Addition, subtraction and multiplication use natural
number arithmetic modulo 2⁶⁴. Comparisons produce `int` values 0 and 1.
Both conditional arms determine the result type, then execution evaluates
only the selected arm. Returning a value converts it to the ABI type.

The `expression` theorem proves type checking succeeds, the evaluator
returns a representable result, and that result agrees with both the
source denotation and emitted C expression. The `emitted` and `accepted`
theorems cover whole units. Their `Program.safe` field covers every
subexpression, even inside an unchosen branch. The `returns` field
covers every argument environment.

The definedness guarantee covers these pure operations on initialized
arguments and excludes out-of-range literals, unbound argument indices
and signed arithmetic. It assumes the emitted grammar and target type
widths. Preprocessing, object storage, other C expressions and native
compiler correctness are outside this semantics. The
[tests](tests/CScalarCases.lean) exercise both ABIs, overflow, rank
conversion, comparison results and malformed expressions.
