# Native scalar parser verification

[ParseProof.lean](ParseProof.lean) takes the checked definitions from
the `Scalar` unit and the actual text of `parser.h`, `cursor.h`, `arena.h`
and `checked.c` through [the self-verification project](self.clean).
The `self` and `scanner` theorems check that scanning and parsing the
scalar implementation yield the same tokens, byte markers, names and
expression trees as the independently certified translation. A single
kernel reduction runs both checks on the actual input. No function list
or success flag is supplied by hand.

## What the parser model proves

The [executable semantics](verify/NativeParse.lean) read the exact
stdint header, track every classified byte using `lexMarked` and process
at most 128 declarations with at most 16 distinct parameters each.
Each expression starts with 65 levels of call budget. An iteration of a
binary operator loop does not consume call depth. Continuing the loop
strictly reduces the unconsumed token length. A rejected input cannot
produce a successful result.

- `classification` shows that the generated `cl_space`, `cl_letter` and
  `cl_digit` decisions agree with the grammar for every character.
  `numeral` proves that for every initial word and any sequence of
  decimal digits, `cl_fits` and `cl_push` give the mathematical value
  exactly when it fits in 64 bits and reject all overflows.
- `scanner` compares the scalar-based scanner with `lexMarked` on
  `checked.c`. It checks token values and spans including whitespace
  and suffixes. Additional cases cover the largest unsigned literal,
  overflow, octal spelling, invalid suffix boundaries, unsupported
  operators and a non-ASCII character whose code matches an operator key.
- `dispatch` covers the actual operator keys, narrowing, widths,
  precedence thresholds and comparison bits of the generated helpers.
  `decisions` instantiates the parser with `cl_bind`, `cl_prec` and
  `cl_test` from the checked scalar program.
- `sound` proves the independent [expression grammar](verify/Parse.lean).
  No dynamic associativity check is needed. A binary operator sends
  its own level plus one to the right operand. The right parser's
  stopping condition guarantees that a subsequent operator binds no
  more tightly than the current one. Equal strengths therefore group
  on the left. Parentheses reset the precedence level.
- `storage` proves that the live prefix is valid and contains exactly
  the tree's node count. The parser appends real [arena records](verify/ArenaOps.lean)
  after their children and reads the condition bits back through lookup.
  The previous subtree stays intact during every later append. Reset
  hides arbitrary prior contents.
- `overflow` proves rejection when every word-valued grammatical tree
  would exceed capacity, including the case of no such tree.
  `NativeParse.full` proves that an exhausted arena returns the sentinel
  without modifying any slot.
- `emit` follows the returned root through [the visitor](verify/Visitor.lean).
  It proves both target expression semantics on all inputs and exact
  prefix-trace and certificate-term strings.
- `file` gives the complete declaration grammar, token byte coverage
  and per-function storage properties for every successful file parse.
  `profile` checks the source against the existing control and arena
  templates.

Run [the parser cases](tests/NativeParse.lean) after building CLean.

```sh
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true toolchain/tests/NativeParse.lean
```

## Scope

The general file proof uses the independent lexer. Equality of the
two complete token streams is a concrete result for `checked.c`.
The scalar-based scanner combines some rejection paths that the C
parser handles later, including adjacent ampersands and vertical bars.
The proofs assume native cursor operations, name lookup, C branch
execution and error exits implement the modeled steps. The model treats
rejection as absence of an accepted output. It does
not prove exact diagnostics, partial output behavior, stack sufficiency
or C library semantics. The source templates detect departures from the
reviewed code, while the token-level theorems establish the model's
properties. A general C abstract-machine refinement for these routines
remains outside this proof.
