# Driver and bootstrap bounds

[Driver.clean](Driver.clean) and [Bootstrap.clean](Bootstrap.clean) bind twelve expressions from the two C translation units. The driver context also covers [internal.h](internal.h) and [checked.h](checked.h). [DriverProof.lean](DriverProof.lean) checks the arithmetic at the target ABI widths and the shared process helper. The release proof requires all five contracts through `CLean.Driver.Verified`.

| Contract | Guarantee |
| --- | --- |
| `allocation` | Accepted file lengths range from zero through 4 MiB. Adding the terminator is exact and every byte offset through the terminator is in the requested allocation. Loop headers have a separate 16 KiB bound. |
| `paths` | The next destination uses one of 32 rows and advances the counter exactly once. Directory and file lengths plus a slash and a NUL fit a 1,100-byte row. |
| `arguments` | Up to 64 host files fit either layout of the 90-entry linker argument vector. The unit and output positions used by the second FTLC run are distinct and in bounds. The suffix comparison starts after at least one byte and ends exactly at the NUL. |
| `bootstrap` | An accepted formatted path fits 256 bytes including its NUL. The native linker guard leaves enough space for the source, output switch, output and null pointer. Both layouts of the 24-entry vector admit all eight host sources. |
| `process` | Both callers wait for the intended child. A failed fork or invalid child ID returns failure without waiting. Only a normal exit with code zero succeeds. |

The slot calculation quantifies over each index in a run of writes. It checks the bound and exact 64-bit addition independently of the native counter. The proof assumes the declared sizes, argument order, caller-supplied buffers, checked nonnegative length conversions and library contracts. It does not establish allocator success or cleanup on all error paths. Context digests detect changes outside the bound expressions. The source anchors, types and extraction remain trusted.

## Child status

The native driver and binder call [wait_success](process.h) after invoking external tools. A single list of commands determines the C spelling and the Lean interpreter. Lean checks the entire header against that spelling. The interpreter treats any read of an unavailable status or an exit code after abnormal termination as a fault.

Assuming the POSIX meanings of `waitpid`, `errno`, `WIFEXITED` and `WEXITSTATUS`, the trace proof rules out those faults for all finite observation sequences. A positive child ID triggers retries only for interrupted calls. Given any finite number of interruptions followed by a different result, the termination proof consumes exactly those interruptions and that one result. An indefinitely blocked wait or unending stream of interruptions offers no termination guarantee. The proof assumes faithful compilation of the shared command model and a live, writable output flag.

## Reproduction

Run `sh toolchain/tests/driver-bounds.sh` after bootstrap. A native binding file at exactly 4 MiB succeeds and one extra byte fails. The proof tests remove the terminator allowance, admit a 33rd destination row, enlarge the host limit, and remove the final argument reservation. Each edit keeps its context digest unchanged. The process tests combine simulated wait errors with real child exits and check that reversing the exit-code test fails source verification.
