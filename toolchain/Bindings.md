# Binding C expressions to Lean

Use a binding file when a C function contains a small number of pure
expressions worth proving independently. CLean reads the expressions from
the current source and emits ordinary Lean definitions. A SHA-256 digest
pins the surrounding code and any additional files listed in the binding.
No annotations, helper calls or runtime checks are added to the C program.

From the repository root, choose fresh outputs.

~~~sh
./build/clean bind examples/binding Bindings.clean /tmp/Terms.lean
./build/clean verify examples/binding/project.clean /tmp/checked
~~~

The first command emits definitions for inspection. The second assembles
the definitions with the handwritten proofs and audits the requested
theorems. The [pixel offset example](../examples/binding) proves the column
check and a formula for the byte offset when it fits in 64 bits. Removing
the cast before multiplication changes the computed offset for row and
stride 65,536 and makes the proof fail. Run `sh toolchain/tests/bind.sh` to
see this distinction tested with both native C and Lean.

## Binding files

One directive per line. Empty lines and lines beginning with # are ignored.
All paths are relative to the project root, even for nested configuration
files. The header specifies one source file, one lowercase context digest,
any number of additional files in digest order and an optional namespace.

~~~text
source offsets.c
context 951bc69b0cb9ff7bbce7bf21210574f495f1b4040b70d5ed2431c2ddbcb718a2
namespace Offsets

guard outside u32:column u32:image->stride=stride |if (
u64 offset u64:image->base=base u32:row u32:image->stride=stride u32:column |\n    return\s
~~~

Each binding gives the kind, Lean definition name, ordered inputs, a vertical
bar and the exact text immediately before the expression. Spaces after the
bar are significant. Use \n, \t, \s and \\ for newline, tab, space and
backslash. Each search starts at the end of the preceding expression and
uses the first matching anchor. Include enough preceding text to identify
the intended location. The delimiter after the expression stays in the
reviewed source.

| Kind | Anchor ending | Meaning |
| --- | --- | --- |
| guard | opening parenthesis | Translate a comparison ending at the matching closing parenthesis to a Lean proposition. |
| u32, u64 | assignment equals sign or return followed by a space | Convert the full expression through the next semicolon to the indicated unsigned result type. |
| cast32 | (unsigned) or (uint32_t) | Require a single parenthesized operand followed by a semicolon and narrow to 32 bits. |
| add32, add64 | exactly the first input name followed by += | Add the right operand to the first input at the common width, then convert back to the destination width. |

An input such as `u32:row` declares a 32-bit parameter. Use
`u64:clock.step=s` for a field with a different Lean name, or
`u64:FRAME_UNIT=631360192512` to substitute an exact constant. Parameters
retain declaration order. Only identifiers or explicit member paths with
a dot or arrow may be bound. Give each definition and parameter a distinct
simple Lean identifier in its scope. A file can contain up to 128 bindings,
128 additional files and 32 inputs per expression. Inputs are NUL-free text
files up to 4 MiB each.

## Supported expressions

The binder models unsigned 32-bit and 64-bit arithmetic on an ABI with
32-bit unsigned int and 64-bit unsigned long long. It accepts parentheses,
the casts (unsigned), (uint32_t), (uint64_t), binary +, -, *, /, %,
and a single top-level comparison (<, <=, >, >=, ==, !=) in guards.
Division and remainder require a nonzero literal or a bound constant.
Decimal literals must be canonical. Suffixes u or U select 32 bits and
ull or ULL select 64 bits. Unsuffixed nonnegative literals must fit in
signed int and occur in an unsigned context. Signed arithmetic, function
calls, indexing, comments inside expressions and side effects are rejected.
Expressions are limited to 128 nodes and 64 levels of parser recursion.

Each binary operation uses C precedence, left associativity and the common
unsigned width of its operands. Intermediate results wrap at that width.
For example, adding a 32-bit product to a 64-bit base first multiplies at
32 bits. A cast on one multiplicand changes that multiplication to 64 bits.

## Reviewing a new context

1. Declare all expression locations and bind the exact C types, constants
   and field spellings. List files supplying ABI declarations, macros or
   other trusted assumptions with one `include path` line per file.
2. Enter 64 zeroes for the initial digest and run the bind command. A valid
   parse reports the observed digest when it differs from the expected one.
3. Review the surrounding source, input types, build assumptions and every
   additional file before recording the digest. Rerun bind and inspect the
   emitted definitions. The digest covers the source bytes with each
   expression replaced by a single zero byte, followed by each additional
   file in declaration order with a zero byte after that file.
4. Add the binding file to a verification project with `bind Bindings.clean`,
   append the Lean proof, require its theorem names and run verify. Write
   mutation tests for expression changes and for changes outside the sites.

The bindings, anchors and type declarations are trusted specifications.
The extractor operates on source text without preprocessing or inferring
types. Review that anchors occur at the intended token boundaries, that
bound inputs are stable values without side effects, and that constants
expand to single values of the declared width. A digest detects changes to
reviewed bytes. It gives no proof about preprocessing, other files, pointer
validity, control flow, whole-function behavior or the compiled binary.
The [audio example](../examples/audio/proof/Bindings.clean) shows seven
ordered bindings, additional source and header inputs, and separate bridge
theorems relating the resulting definitions to a mathematical model.
