# Scalar emitter proof

The [scalar frontend](frontend.c) stores a tree in a fixed arena. Its walker
enters a node at phase zero and emits one new phase after each child. The
callback writes C and Lean, a prefix trace and a proposed Lean syntax tree.
A separate stream records token coverage.

## What the proof checks

[Visitor.lean](verify/Visitor.lean) defines the representation relation
`Describes` between an arena index and a scalar expression. Leaves carry
the actual 64-bit literal or argument index. Binary nodes carry the
operator's 16-bit code, its comparison bit and two children. A conditional
has three children. An append preserves every older representation.

- `Describes.outputs` proves traversal succeeds on a valid arena and all
  four streams exactly match the independent renderers. The proof handles
  arbitrary shared children. Each visit emits the referenced subtree.
- `Describes.semantics` relates both emitted expressions to the source
  result for every assignment of the arguments to 64-bit words. This
  uses the [target grammars](verify/Emit.lean) and the well-formedness
  condition implied by a successful parse.
- [VisitorSource.lean](verify/VisitorSource.lean) renders the conditional
  tests, fixed format fragments, operators and writes from the same
  output programs used for the event semantics. The surrounding source
  is fixed. [EmitProof.lean](EmitProof.lean) checks the entire captured
  frontend against this profile and proves the low-byte-first spelling
  loop terminates within three writes per operator. The spelling and
  precedence decisions use the checked scalar functions.
- `Emitter.assembled` proves the declaration and file output from each
  parsed arena snapshot, including headers, parameter indices, names,
  separators, function order and terminators. Both generated units
  satisfy the target grammars. `Emitter.replay` applies this result to
  the parser replay on [checked.c](checked.c) and reproduces the four
  output streams and token coverage checked during bootstrap.
- `Visitor.Complete` binds the C source, byte marks, trace, generated C,
  Lean definitions and proposed term to one deterministic parse. The
  preflight checks the proposal as string data before elaborating the
  generated definitions. The kernel then proves the same equalities.
  `Visitor.unique` excludes any other successfully checked streams for
  that source. `Visitor.truncation` excludes a shorter stream even if
  all other streams change. The compiler project applies that theorem
  to the actual translation of [checked.c](checked.c).

## Replaying the checks

From the repository root, use fresh output directories.

~~~sh
make
./build/clean verify toolchain/self.clean build/self-review
LEAN_PATH=build/verify lean -j2 -DwarningAsError=true toolchain/tests/VisitorCases.lean
~~~

[VisitorCases.lean](tests/VisitorCases.lean) checks shared child slots,
a maximum-width literal, a Unicode comparison, a three-character bitwise
operator and a failed rank guard. The native [mutation tests](tests/self.sh)
also change individual C or Lean outputs while keeping the other streams
fixed.

## Assumptions

The source profile gives the specified interpretation to the supported C
tests, fixed format strings, casts, calls and stream writes. It assumes a
valid immutable arena, independent output streams, correct C library
formatting and successful I/O. Source pinning of the surrounding code
detects changes. It supplies no independent semantics for arbitrary C,
the host compiler or the OS. The truncation theorem is about successful
certificate validation. It does not establish that every native I/O
failure is handled, that incomplete files are removed or that the
certificate runner itself is trustworthy.
