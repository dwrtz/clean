# Compact scanner against source-built Blood on Apple M4

The promoted five-byte code reduced `error_count` from 9.827 to
6.852 ms and won all 16 pairs against the previous CLI. Blood
took 7.432 ms. The overlapping bbench `literal` ratio was 1.257×
by independent medians. Its paired comparison with Blood was
inconclusive. Neither five-byte task reached 2×.

The earlier Apple production executable is the one measured at
`465af63`, identical to the comparison control at `7f595fd`. The
[host record](plain/host.txt) and [holdout freeze](../../../compact/results/apple/cli-freeze.json)
identify both cgrep executables. Upstream `ce0be1b` contains the
Linux/x86 performance work and was not run on this M4. The JSON
binary was identical across builds. The [two promotion votes](../../../compact/README.md)
used independent, newly generated workloads before the Blood suites.

## Process harness

**2/20 at 2×**, geometric mean **1.412×**. [Sixteen balanced rounds](plain/samples.csv)
followed two warmups with drained pipes. The two passes used unchanged
paths. The `lib_count` median was 9.3% slower than the previous CLI
and won 6/16 pairs. It was also slower on the first run. This task
counts the three-byte literal `lib`, outside the new dispatch.
The separate `edge_lines` workload was 5.9% slower. These diagnostics
do not establish a cause.

An `otool -tv` comparison of the two measured binaries found 463
instructions in `_count_short` in each. Its start moved 36 bytes.
After expressing internal branch destinations relative to the
function start, only four loads differed. They accessed the same
16 mask weights at different addresses, confirmed with
`otool -s __TEXT __const`. This observation is specific to the two
builds and supplies no proof about linked instructions.

| Process workload | Previous ms | Winner ms | Blood ms | Blood / winner |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 12.430 | 12.312 | 24.696 | 2.006× |
| `dev_names` | 12.587 | 12.804 | 11.878 | 0.928× |
| `arch_count` | 13.490 | 13.448 | 13.163 | 0.979× |
| `lib_count` | 8.604 | 9.403 | 15.065 | 1.602× |
| `edge_lines` | 16.139 | 17.093 | 24.663 | 1.443× |
| `dense_count` | 16.888 | 16.665 | 79.309 | 4.759× |
| `error_count` | 9.827 | 6.852 | 7.432 | 1.085× |
| `big_packages` | 9.100 | 9.026 | 11.319 | 1.254× |
| `package_fields` | 10.436 | 10.275 | 14.074 | 1.370× |
| `sections` | 9.112 | 9.380 | 11.832 | 1.261× |
| `slow_nodes` | 10.873 | 10.662 | 13.057 | 1.225× |
| `sensor_fields` | 11.580 | 11.638 | 15.871 | 1.364× |
| `log_regex` | 14.602 | 14.603 | 16.821 | 1.152× |
| `array_filter` | 9.357 | 9.646 | 17.354 | 1.799× |
| `log_count` | 13.025 | 13.104 | 16.843 | 1.285× |
| `json_levels` | 9.919 | 9.842 | 18.371 | 1.867× |
| `json_select` | 10.116 | 9.931 | 19.630 | 1.977× |
| `tiny_files` | 100.069 | 99.978 | 117.054 | 1.171× |
| `compiler` | 32.342 | 32.046 | 33.204 | 1.036× |
| `rare` | 33.695 | 33.699 | 35.430 | 1.051× |

## bbench

**0/12 at 2×**, geometric mean **1.243×**. The [three-way suite](plain/bbench/samples.jsonl)
used three warmups and ten samples per tool. The final three columns
come from a [separate four-way comparison](with-main/samples.jsonl)
using the original `--with-main` slot for the previous Apple CLI.
Ratios use the unrounded medians of the three-way suite. The two
suites overlap and are scored separately.

| bbench task | Sink | Winner ms | Blood ms | Blood / winner | Control previous ms | Control winner ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.607 | 16.985 | 1.248× | 14.765 | 14.514 | 16.928 |
| `jq_array` | pipe | 9.286 | 16.810 | 1.810× | 9.076 | 9.231 | 16.914 |
| `jq_levels` | pipe | 9.672 | 17.824 | 1.843× | 9.234 | 9.382 | 17.737 |
| `jq_select` | pipe | 9.661 | 18.910 | 1.957× | 9.758 | 9.986 | 20.058 |
| `regex_count` | null | 11.950 | 15.860 | 1.327× | 12.530 | 12.652 | 16.528 |
| `error_latency` | null | 9.940 | 10.187 | 1.025× | 10.368 | 10.629 | 11.002 |
| `literal` | pipe | 6.720 | 8.445 | 1.257× | 9.848 | 6.727 | 7.802 |
| `tree` | null | 109.582 | 120.749 | 1.102× | 119.675 | 123.967 | 140.734 |
| `compiler` | pipe | 57.495 | 49.665 | 0.864× | 56.784 | 55.679 | 51.120 |
| `code` | null | 35.052 | 34.127 | 0.974× | 43.952 | 44.804 | 43.335 |
| `name` | null | 38.877 | 39.778 | 1.023× | 40.796 | 38.883 | 39.289 |
| `rare` | null | 36.803 | 37.854 | 1.029× | 36.487 | 36.349 | 37.114 |

## Conditions and first run

Apple Clang 21.0.0 on macOS 26.5.2 arm64. Before the completed run,
CPU samples were 93.29% and 91.75% idle. There was no CPU affinity.
No Lean checks or builds ran during the comparisons. The runner used
private copies of the original inputs, fresh processes, strict mode,
original worker limits and output sinks, and full output parity.
Blood persistent caching was disabled. No indexes, file lists,
grouped queries or preprocessing contributed to these scores.
OS file pages may be warm.

The [first run](initial/README.md) finished recording both suites.
Editing the shell wrapper before it exited caused a trailing shell
error. Its records passed replay and remain separate. The table above
uses the complete repeat with the wrapper digest checked before and
after. The JSON task `jq_select` moved from 2.011× to 1.957×,
accounting for the difference in bbench threshold counts.

## Reproduction

From the repository root, `make -C examples/blood replay-compact`
checks the records and prints both sets of tables. To repeat the
direct suites with the previous production control, build CLean
and the [source-built rivals](../README.md#reproduction), then run
on a quiet M4.

```sh
export LEAN="$(elan which lean)" HOST_CC=clang
make -C examples/blood target-tools
python3 examples/blood/compact/review.py blood --cli examples/blood/build/cgrep
```

The [helper](../../../compact/review.py) rebuilds the pre-dispatch
version in temporary storage and passes both binaries to the
[runner](../../../adaptive/blood.sh). The resulting directory
retains the actual executables, hashes and raw samples.
