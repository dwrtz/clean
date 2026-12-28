# Checking call order in C

Use `flow` inside a [verification project](Projects.md) to prove properties of a function's direct calls. It works with existing C files. It emits a control tree as verification evidence and leaves the compiled program unchanged.

```sh
make
./build/clean verify examples/flow/project.clean build/flow
```

The [example](../examples/flow/pipeline.c) processes a variable number of parts and has two ways to finish. Both perform two comparisons before publishing. Rejection can terminate the function early. The [policy](../examples/flow/Policy.lean) checks both an ordering rule and a completion rule.

```lean
def policy : List Rule := [⟨"compare",2,some "publish"⟩, ⟨"publish",1,none⟩]
```

The first rule requires two earlier calls to `compare` at every call to `publish`. The second requires at least one publication on every successful return, including implicit fallthrough. An ordering rule alone permits a function that never publishes. A function that never returns normally can satisfy both. CLean's [own policies](HostProof.lean) additionally check that the named operations appear in the source tree. Syntactic presence does not establish reachability.

## From a file to a theorem

1. Append an import of `FlowCheck` before the directive. For example, `flow calls pipeline.c` emits the exact file as `callsSource` and the proposed `CLean.Flow.Unit` as `calls`.
2. The [native reader](flow.h) matches delimiters in a token table. The [Lean reader](verify/FlowCheck.lean) independently groups nested tokens. During elaboration it reconstructs the function list, names, order and control trees from the literal and rejects any disagreement. The bootstrap repeats this step on the files staged for native compilation.
3. State the policy in Lean. Prove `rules calls "pipeline" policy = true` by kernel reduction. [Flow.lean](verify/Flow.lean) proves soundness by induction over finite executions. The example uses `evidence`, `before` and `completed` to derive the quantified properties. Use `scope` and `scope_sound` to restrict which functions can issue selected calls.

The checker carries a lower bound on completed prerequisite calls. It takes the smaller bound at a join, checks each return separately and grants no guaranteed progress for a loop. It checks an iteration at the incoming bound, so any subsequent iteration has at least as much credit. The proof has no loop-unrolling limit. It covers prefixes represented by stopping executions and makes no claim that a loop eventually finishes.

| C form | Interpretation |
| --- | --- |
| Standalone direct call, or a direct call as the entire return expression | Nested argument effects happen before the outer call. Only the completed outer call earns credit. |
| Calls in other expressions | Any listed name may occur any number of times, in any order, including zero times. They can trigger restrictions and earn no credit. |
| `if`, `else` | Either branch may run. The checker does not infer relations between conditions. |
| `for`, `while`, `do` | Any finite sequence of tests, updates and bodies, including zero. A jump can break or continue. This includes final failed tests and deliberately loses precision. |
| Braced `switch` | Exposes all potential calls in the body. Fallthrough, return and jump are possible. Cases earn no credit. |
| `return` and normal completion | Check the exit obligation. A return skips the rest of its enclosing sequence. |
| Standalone `reject`, `exit`, `_exit` | Record the call and stop execution. The interface assumes these calls never return. |

## Assumptions and limits

This is a lexical, intraprocedural profile of structured C before preprocessing. The C compiler still checks syntax and types. Supply a valid translation unit with ordinary direct function declarators and unambiguous callee names. The checker rejects unsupported transfers, block typedefs, complex parameter declarations, line splices, trigraphs, digraphs and several forms of computed calls. It limits the input to 65,536 tokens, 256 functions, 512 statements per block and a depth bound of 96 on groups and statements.

File-scope directives are skipped. Review macro expansion, included definitions, name resolution, pointer aliases and callback behavior. For example, CLean counts `command` as a call and assumes its reviewed macro invokes the process driver. A function pointer used through an ordinary identifier is recorded under that identifier. A call event carries a name, without arguments, return values or side effects inside callees. A count of two comparisons alone tells you nothing about their operands. The bootstrap also pins the surrounding C and actually compares both directories.

The elaboration checks are executable checks. The kernel proves the trace properties of the accepted trees. The remaining bridge from C executions to these traces, including defined behavior and the contracts of called functions, is an assumption. These rules do not prove arbitrary C memory safety.

## Independent consumers

The self-test includes an additional proof over the installed `clean_bootstrap` tree. [HostCases.published](tests/HostCases.lean) states that every normally completed trace contains the ordered subsequence `snapshot`, `build_checker`, two `stage` calls, two `compare` calls and `publish`. Other calls can occur between those events. The theorem states its own sequence independently of the policy definitions in `HostProof.lean`.

The project test uses the public binder on [eight expressions](tests/FlowBounds.clean) from the extractor. [FlowBounds.lean](tests/FlowBounds.lean) models token insertion and matched delimiter pushes and pops. It proves that every live stack index and every completed pair refers to earlier tokens, that the stack stays within 96 entries and that skipping a matched group decreases the number of tokens left. This assumes the C implementation follows the modeled stack operations. The test separately checks a changed guard that admits a 97th opener.

[Pipeline mutations](tests/flow.sh) test the public entry point and deliberately forge a control tree. [Host mutations](tests/HostCases.lean) disable required operations in each of the eight C files and exercise syntax restrictions and forbidden calls.
