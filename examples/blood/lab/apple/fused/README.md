# Fused counter on Apple M4

This run follows the [verified NEON promotion](../../../../../toolchain/Optimization.md#fused-neon-scan)
in `20ca666`. The [earlier Apple run](../README.md) and archived x86 results
are separate. The workload definitions, worker limits, output destinations
and comparison policy are unchanged. No index, query grouping, saved file
list or persistent search cache contributes to this score.

## Isolating the rewrite

Only `lib_count` calls the one-to-four byte counter among the original
workloads. In a separate [paired process control](change/samples.csv)
the previous cgrep took 11.06 ms and the promoted one took 9.39 ms,
a 1.18× improvement with **12/16** wins. Blood took 14.54 ms in that
control. The previous executable matches the [initial native build](../plain/host.txt).
The promoted executable is identical across the control and both suites.
These are fresh command timings including process launch. The 1.61×
kernel result measures repeated calls on generated inputs.

## Original suites

The baseline is the [Darwin port of main](../baseline.py) at `c024b2c`.
The [host log](plain/host.txt) identifies every executable including
the previously source-built Blood tools. Apple Clang 21.0.0 compiled
the native wrappers at `-O3`, using plan 3 for cgrep and 6 for cjq.
The final two preflight samples showed 80.60% and 79.60% idle. No
builds or Lean jobs ran concurrently. The workstation had no CPU
affinity or enforced load limit. Only `lib_count` exercises the changed
path, so movements elsewhere should be treated as run-to-run variation.

The [process harness](plain/samples.csv) used 16 balanced rounds after
two warmups, a drained pipe and exact output checks with sorted tree
output. The [three-way bbench suite](plain/bbench/samples.jsonl) used
three warmups, ten samples per tool and the original sinks. A separate
[four-way control](with-main/samples.jsonl) ran bbench with main included.
CLean ran with `--strict-fast` throughout. Blood caching was disabled.
The suites overlap. Each score uses the unrounded wall medians.

The process suite reached **1/20** at 2×, with a geometric mean of
**1.376×**. Only `dense_count` passed. The new `lib_count` won 16 of
16 pairs against main. Its median here was 12.795 ms, compared with
9.39 ms for the same executable in the earlier control. This variation
is why the speedups compare only tools within each run.

| Process workload | Main port ms | Verified ms | Blood ms | Blood / verified |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 15.133 | 15.451 | 30.826 | 1.995× |
| `dev_names` | 15.396 | 15.272 | 13.944 | 0.913× |
| `arch_count` | 16.128 | 15.863 | 14.758 | 0.930× |
| `lib_count` | 17.812 | 12.795 | 20.250 | 1.583× |
| `edge_lines` | 23.381 | 23.287 | 34.905 | 1.499× |
| `dense_count` | 21.404 | 20.740 | 98.537 | 4.751× |
| `error_count` | 13.669 | 13.459 | 10.535 | 0.783× |
| `big_packages` | 11.866 | 12.038 | 15.023 | 1.248× |
| `package_fields` | 13.904 | 13.766 | 19.202 | 1.395× |
| `sections` | 11.817 | 11.581 | 15.170 | 1.310× |
| `slow_nodes` | 14.497 | 14.448 | 17.433 | 1.207× |
| `sensor_fields` | 16.134 | 16.103 | 21.307 | 1.323× |
| `log_regex` | 18.646 | 18.717 | 22.486 | 1.201× |
| `array_filter` | 13.158 | 12.996 | 23.263 | 1.790× |
| `log_count` | 17.434 | 17.440 | 22.816 | 1.308× |
| `json_levels` | 13.885 | 14.141 | 26.390 | 1.866× |
| `json_select` | 13.621 | 13.453 | 26.453 | 1.966× |
| `tiny_files` | 125.593 | 125.405 | 143.368 | 1.143× |
| `compiler` | 46.285 | 45.151 | 42.798 | 0.948× |
| `rare` | 44.645 | 44.362 | 43.084 | 0.971× |

The bbench suite reached **1/12** at 2×, with a geometric mean of
**1.179×**. The only pass, `jq_select`, uses the unchanged jq executable.
The five-byte `ERROR` literal and the directory tasks bypass the verified
counter. The 2× goal remains open.

| bbench task | Sink | Verified ms | Blood ms | Blood / verified | Control main ms | Control verified ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 17.711 | 21.353 | 1.206× | 17.128 | 17.118 | 20.179 |
| `jq_array` | pipe | 12.920 | 23.916 | 1.851× | 12.753 | 13.199 | 23.829 |
| `jq_levels` | pipe | 12.818 | 24.523 | 1.913× | 13.053 | 13.241 | 24.446 |
| `jq_select` | pipe | 13.079 | 26.312 | 2.012× | 13.923 | 13.819 | 27.765 |
| `regex_count` | null | 19.843 | 26.285 | 1.325× | 16.750 | 16.818 | 21.938 |
| `error_latency` | null | 14.493 | 15.019 | 1.036× | 13.520 | 13.393 | 13.852 |
| `literal` | pipe | 13.297 | 10.914 | 0.821× | 13.081 | 12.844 | 10.762 |
| `tree` | null | 125.638 | 134.043 | 1.067× | 126.296 | 128.326 | 135.553 |
| `compiler` | pipe | 71.770 | 67.715 | 0.944× | 71.404 | 74.250 | 67.587 |
| `code` | null | 44.081 | 39.527 | 0.897× | 50.201 | 48.193 | 45.570 |
| `name` | null | 45.679 | 41.443 | 0.907× | 41.996 | 43.015 | 39.651 |
| `rare` | null | 42.819 | 39.165 | 0.915× | 40.998 | 41.881 | 38.645 |

## Directory I/O experiment

[The lab](../profile.py) tested two changes independently on the pinned
2,388-file compiler corpus. The `-128k` variants start each worker with
128 KiB instead of 32 KiB. The `-path` variants exercise the existing full
path fallback for all files, skipping duplication of parent descriptors.
Only the immutable benchmark tree was used for this diagnostic. The
queued scheduler and link-count sorting were off. Every strict numbered
`pub fn` process wrote to a drained pipe and matched sorted rg output
with duplicates preserved.

[Raw results](reads.csv) have 14 uninstrumented rounds for elapsed time
and four instrumented rounds for phases. Each phase is a median of sums
of exclusive milliseconds over workers, which overlap. Open/read includes
close, buffer growth and suffix handling. Retired time runs from worker
exit until join. The stock walker has no condition-variable wait.
`single` is one worker and `stock` is six.

| Walker | Elapsed ms | Enumeration ms | Open/read ms | Scan ms | Format ms | Retired ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `single` | 86.192 | 5.402 | 53.931 | 17.849 | 1.528 | 0.001 |
| `single-128k` | 82.016 | 5.430 | 52.615 | 15.940 | 1.504 | 0.011 |
| `single-path` | 83.548 | 5.275 | 53.073 | 17.517 | 1.459 | 0.002 |
| `single-path-128k` | 83.172 | 5.228 | 55.595 | 16.747 | 1.595 | 0.009 |
| `stock` | 39.138 | 5.193 | 129.704 | 18.485 | 1.881 | 0.688 |
| `stock-128k` | 38.239 | 5.271 | 129.373 | 16.795 | 1.764 | 0.495 |
| `stock-path` | 38.582 | 5.361 | 131.908 | 18.546 | 1.993 | 0.597 |
| `stock-path-128k` | 38.368 | 5.156 | 130.551 | 16.246 | 1.804 | 0.775 |

**KEEP** the stock I/O settings. Larger buffers reduced median elapsed
time by 4.8% with one worker and 2.3% with six. The open/read change
at six workers was below 0.3%. This exploratory test had no independent
file-tree holdout. The [worker retirement test](../README.md) still
reproduced five early retirements and one late publication without
waiting, and zero of both when waiting for active producers.

## Reproduce

Run `make -C examples/blood replay-apple` from the root to verify the saved
ledgers and print both sets of tables. Use the [source setup](../README.md#reproduction)
to remeasure main, the new build and Blood. For the incumbent control,
build the preceding verified source outside the checkout. The commands
below assume the native tools, corpus and source-built rivals are ready.
They leave the promoted checkout intact.

```sh
set -eu
export LEAN="$(elan which lean)"
previous=$(mktemp -d)
git archive 572852f | tar -x -C "$previous"
make -C "$previous"
make -C "$previous/examples/blood"
cd examples/blood
COMPARE_BEFORE="$previous/examples/blood/build" HOST_CC=clang sh lab/run.sh
python3 lab/apple/profile.py --test
python3 lab/apple/profile.py --reads
```
