# M4 release compared with the reviewed main port

On 2026-12-30 the second comparison reached 2× on **3/20 process
workloads** (1.481× geometric mean) and **1/12 bbench tasks** (1.382×).
The process passes were `dependencies`, `dense_count` and `json_select`.
The bbench pass was `jq_select`. No directory task reached 2×.
These two suites overlap. Keep them separate from each other and from
the [production run](README.md#direct-blood-comparison).

The [control hash](results/main-port/plain/host.txt) matches the original
[arm64 port](../plain/host.txt) of reviewed main at `c024b2c`.
The trial is the same [frozen M4 binary](results/holdout/freeze.json).
The public harnesses and all other executable hashes are unchanged.
The new upstream `origin/main` at `ce0be1b` includes the Linux work
and requires x86 intrinsics and Linux directory records. It cannot run
natively here. The [historical Linux measurements](../README.md#historical-observations)
have no weight in either Apple comparison.

The last two [idle readings](results/host.txt) were 88.72% and 94.16%.
The CPU was unpinned. Timing variability can move unchanged commands
across the 2× threshold.

## Process harness

The [raw order and timings](results/main-port/plain/samples.csv) include
two full-output directory comparisons. The trial beat the reviewed port
in all 16 pairs on both `compiler` and `rare`. Median CPU times fell
from 129.444 to 72.328 ms and 128.475 to 69.903 ms respectively.

| Process workload | Main port ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.714 | 11.608 | 23.625 | 2.035× |
| `dev_names` | 11.550 | 12.270 | 10.242 | 0.835× |
| `arch_count` | 12.231 | 11.639 | 10.868 | 0.934× |
| `lib_count` | 11.971 | 8.360 | 14.207 | 1.699× |
| `edge_lines` | 16.416 | 16.081 | 24.637 | 1.532× |
| `dense_count` | 16.541 | 16.033 | 78.199 | 4.877× |
| `error_count` | 9.216 | 5.833 | 7.201 | 1.234× |
| `big_packages` | 8.834 | 8.744 | 10.757 | 1.230× |
| `package_fields` | 9.719 | 9.780 | 13.904 | 1.422× |
| `sections` | 8.826 | 8.942 | 11.552 | 1.292× |
| `slow_nodes` | 10.778 | 10.268 | 12.764 | 1.243× |
| `sensor_fields` | 11.463 | 11.515 | 15.449 | 1.342× |
| `log_regex` | 13.409 | 13.636 | 16.333 | 1.198× |
| `array_filter` | 9.557 | 9.623 | 17.368 | 1.805× |
| `log_count` | 12.381 | 12.325 | 16.418 | 1.332× |
| `json_levels` | 9.766 | 9.690 | 18.181 | 1.876× |
| `json_select` | 9.855 | 9.862 | 20.030 | 2.031× |
| `tiny_files` | 88.563 | 88.042 | 105.666 | 1.200× |
| `compiler` | 27.343 | 20.960 | 29.645 | 1.414× |
| `rare` | 26.696 | 19.922 | 29.581 | 1.485× |

## bbench

The [original bbench runs](results/main-port/plain/bbench/samples.jsonl)
keep the original output sinks. The last three columns come from the
[extra four-program run](results/main-port/with-main/samples.jsonl).

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control main port ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.543 | 14.892 | 1.187× | 12.382 | 12.594 | 14.760 |
| `jq_array` | pipe | 9.081 | 16.563 | 1.824× | 9.035 | 9.011 | 16.555 |
| `jq_levels` | pipe | 9.192 | 17.559 | 1.910× | 9.233 | 9.088 | 17.689 |
| `jq_select` | pipe | 9.374 | 18.842 | 2.010× | 9.337 | 9.217 | 18.745 |
| `regex_count` | null | 11.583 | 15.420 | 1.331× | 11.711 | 11.602 | 15.300 |
| `error_latency` | null | 9.630 | 9.980 | 1.036× | 9.396 | 9.583 | 9.816 |
| `literal` | pipe | 5.758 | 7.087 | 1.231× | 9.397 | 5.564 | 7.150 |
| `tree` | null | 87.894 | 103.472 | 1.177× | 85.739 | 87.108 | 105.132 |
| `compiler` | pipe | 50.518 | 46.470 | 0.920× | 50.436 | 50.481 | 45.839 |
| `code` | null | 19.824 | 28.137 | 1.419× | 26.345 | 18.895 | 28.668 |
| `name` | null | 19.891 | 28.278 | 1.422× | 25.770 | 19.201 | 28.855 |
| `rare` | null | 18.404 | 29.040 | 1.578× | 25.942 | 18.203 | 28.928 |
