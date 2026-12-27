# Concurrent map

This example preserves the M18 concurrent hash map. During a resize, writers clear and copy bounded slices of the next table. Readers can pin an older generation until they finish.

Run these commands at the repository root.

| Command | What it checks |
| --- | --- |
| `make demo` | Inserts 1,024 keys, checks an overwrite across publication and reclaims the old table. |
| `make verify` | Builds all three profiles, checks the demos, audits 265 Lean declarations and compares 82,944 C and Lean trace entries. |
| `make replay` | Also checks fresh objects against the five original SHA-256 digests. Requires Debian Clang 19.1.7 (3+b1) via `CLANG`. |

Start with [the example](examples/delayed.c), [the public headers](include/) and [the implementation](runtime/delayed_map.c). [The verifier](../toolchain/map.c) checks a private copy of the [pinned inputs](SHA256SUMS), measures the compiled schedule widths and assembles the [Lean proof sections](proof/) in order. These sections share one module. The [proof and trace digests](tests/replay.sha256) preserve the original evidence without storing duplicate generated files.

This replay checks a fixed implementation and its models. It does not establish correctness for arbitrary changes to the runtime or for all native thread interleavings. The [historical release](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones/m18) includes the full experiments, reports and original object files.
