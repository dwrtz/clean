# Adaptive five-byte CLI against source-built Blood

The trial beat Blood on both affected five-byte commands in median
wall time. On `error_count` it won 15/16 pairs against production.
On `literal` bbench classified its comparison with Blood as
inconclusive. Neither reached 2×. The independent [shipping decision](../../../adaptive/README.md)
was **KEEP** because the short kernel workload regressed.

These are fresh M4 results. The [host record](plain/host.txt) identifies
both executables from the [whole-command holdout](../../../adaptive/results/apple/cli-freeze.json).
Production here is the Apple branch at `7f595fd`. Upstream main advanced
to `ce0be1b` with the former x86 performance experiments. That build
uses x86 intrinsics and Linux interfaces unavailable on this host.
The earlier [Apple port of c024b2c](../baseline.py) and [earlier trial](../five/README.md)
have separate tables. This run compares the actual shipping Apple
binary with the adaptive trial. The JSON executable is identical
across both builds.

The last two CPU readings before the suites were 85.76% and 86.51%
idle. No builds or Lean jobs were running during the suites. No CPU
affinity or load limit was enforced. The [runner](../../../adaptive/blood.sh)
uses private copies of the ordinary corpora, fresh processes,
`--strict-fast`, original worker limits and output sinks. Blood's
persistent cache was disabled. No indexes, saved file lists, grouping
or preprocessing contribute to these results. OS pages may be warm.
Each harness checks full output parity, sorting tree results where
necessary. Ratios use unrounded medians. The two suites overlap.

## Process harness

[Sixteen balanced rounds](plain/samples.csv) followed two warmups
with drained pipes. **2/20** reached 2×. The geometric mean was
**1.429×**. Both passes use unchanged code paths.

| Process workload | Production ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.659 | 11.879 | 24.152 | 2.033× |
| `dev_names` | 12.632 | 12.092 | 11.971 | 0.990× |
| `arch_count` | 13.084 | 12.087 | 12.095 | 1.001× |
| `lib_count` | 8.593 | 8.627 | 14.534 | 1.685× |
| `edge_lines` | 17.260 | 17.289 | 25.347 | 1.466× |
| `dense_count` | 16.782 | 16.831 | 79.252 | 4.709× |
| `error_count` | 9.426 | 6.182 | 7.318 | 1.184× |
| `big_packages` | 9.320 | 8.982 | 11.115 | 1.237× |
| `package_fields` | 10.015 | 10.218 | 13.720 | 1.343× |
| `sections` | 8.971 | 8.993 | 11.837 | 1.316× |
| `slow_nodes` | 10.685 | 10.433 | 13.375 | 1.282× |
| `sensor_fields` | 11.114 | 11.458 | 15.066 | 1.315× |
| `log_regex` | 13.402 | 13.571 | 15.402 | 1.135× |
| `array_filter` | 9.507 | 9.387 | 17.267 | 1.839× |
| `log_count` | 12.039 | 12.468 | 15.304 | 1.228× |
| `json_levels` | 9.507 | 9.500 | 18.287 | 1.925× |
| `json_select` | 9.734 | 9.845 | 19.168 | 1.947× |
| `tiny_files` | 88.094 | 88.292 | 97.781 | 1.107× |
| `compiler` | 27.331 | 27.103 | 28.779 | 1.062× |
| `rare` | 26.618 | 26.499 | 28.814 | 1.087× |

## bbench

[Three-way bbench](plain/bbench/samples.jsonl) used three warmups and
ten samples per tool. **1/12** reached 2×. The geometric mean was
**1.246×**. The pass, `jq_select`, uses the unchanged cjq.
The three control columns come from a [separate four-way comparison](with-main/samples.jsonl).
Its existing `--with-main` slot held the production Apple binary.
The trial's `literal` median in that control was 5.68 ms against
9.29 ms for production. The regex task `error_latency` does not
take the single-literal path.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control production ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.039 | 14.803 | 1.135× | 13.465 | 13.184 | 15.629 |
| `jq_array` | pipe | 9.043 | 16.461 | 1.820× | 8.982 | 9.140 | 16.612 |
| `jq_levels` | pipe | 9.066 | 17.440 | 1.924× | 8.976 | 9.216 | 17.555 |
| `jq_select` | pipe | 9.456 | 19.020 | 2.011× | 9.295 | 9.252 | 18.685 |
| `regex_count` | null | 12.027 | 15.271 | 1.270× | 11.867 | 11.839 | 15.809 |
| `error_latency` | null | 10.710 | 10.281 | 0.960× | 9.536 | 9.715 | 9.614 |
| `literal` | pipe | 5.849 | 7.476 | 1.278× | 9.285 | 5.683 | 7.270 |
| `tree` | null | 86.137 | 94.375 | 1.096× | 84.663 | 85.858 | 95.810 |
| `compiler` | pipe | 50.995 | 46.365 | 0.909× | 49.906 | 49.987 | 45.971 |
| `code` | null | 26.202 | 26.804 | 1.023× | 25.780 | 26.396 | 27.354 |
| `name` | null | 26.211 | 28.158 | 1.074× | 25.392 | 26.041 | 27.175 |
| `rare` | null | 25.715 | 26.402 | 1.027× | 26.132 | 26.825 | 28.030 |

## Reproduce

From the root use `make -C examples/blood replay-adaptive` to
verify the records and print the tables. For a new run, build
CLean, install the [pinned source-built rivals](../README.md#reproduction)
and use the commands below in `examples/blood`. The script writes
a new results directory under `build/` and prints its path.

```sh
set -eu
export LEAN="$(elan which lean)"
make HOST_CC=clang target-tools
log=$(mktemp)
make adaptive-candidate >"$log"
cli=$(sed -n 's/^Trial CLI in //p' "$log")
test -x "$cli"
python3 compact/review.py blood --previous --cli "$cli"
```
