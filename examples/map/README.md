# Concurrent map

During a resize, writers clear and copy bounded slices of the next table. Readers can pin an older generation until they finish. Start with [the example](examples/delayed.c), [the public headers](include/) and [the implementation](runtime/delayed_map.c).

Run these commands at the repository root with Lean 4.24.0 on `PATH`. The default C compiler is FTLC on Linux and Clang on macOS. Use `make CC=gcc verify` to run the same tests with GCC.

On Darwin the mutex occupies the second 64 bytes of each shard. Writer
bookkeeping follows the root in the first 64 bytes. The allocation and
alignment assertions still apply. The dispatcher recomputes the remaining
monotonic interval after each relative sleep. The native replay uses the
same historical Lean and trace hashes on both platforms.

| Command | What it checks |
| --- | --- |
| `make demo` | Inserts 1,024 keys, checks an overwrite across publication and reclaims the old table. |
| `make verify` | Audits the proof and runs the native comparisons for all three profiles. |
| `make replay` | Also compares fresh objects with the five [historical SHA-256 digests](tests/objects.sha256). Requires Debian Clang 19.1.7 (3+b1) via `CLANG`. |

## Proof replay

To keep the checked module for inspection, choose a fresh output directory and run the public verifier directly.

```sh
make
./build/clean verify examples/map/project.clean build/map-proof
```

[The project file](project.clean) pins [SHA256SUMS](SHA256SUMS), which binds 32 inputs. CLean checks its private copies under `build/map-proof/source`, assembles [the proof sections](proof/) into `Checked.lean`, verifies its historical digest and audits the 265 declarations in [Audit.lean](proof/Audit.lean) in order. The extra blank lines around the schedule preserve the original module byte for byte.

## Native comparisons

[The test script](tests/verify.sh) runs the verifier in a temporary directory. It also tests that changing the schedule fails, even after recomputing the corresponding digest in the manifest.

The script builds the standard, fast and smooth profiles from the checked copies. It runs both demos for each profile and compares the compiled divisors and step widths with the values evaluated from `Checked.olean`. The [Lean workload](tests/DelayedCases.lean) imports that same module and reproduces all 82,944 entries from [the C workload](tests/delayed_cases.c). The [proof and trace digests](tests/replay.sha256) bind both results to the M18 release.

The [table worker](tests/unit.c) is compiled with and without its three contract comments. FTLC stores source text in objects, so the test compares the complete machine listings from `-S` and checks all three function labels. GCC and the pinned Clang replay compare object files directly.

These checks cover a fixed implementation, its models and the tested workloads. They do not establish correctness for arbitrary runtime changes or all native thread interleavings. The [historical release](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones/m18) contains the experiments, reports and original object files.
