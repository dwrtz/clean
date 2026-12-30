# Direct Blood results on the M4

Measured 2026-12-30 after the [KEEP decision](README.md#fresh-holdout).
The challenger is the exact verified `direct4` executable in both
comparisons. Each used fresh processes on live inputs with warm OS file
caches. All grep commands on our side used strict mode. Both suites
checked output parity, retained the original sinks and worker limits
and excluded indexes, saved file lists, persistent caches, grouped
queries and preprocessing. The cjq executables were byte-identical.
These are overlapping suites. Each retains its own score.

The [machine and compiler](results/host.txt) were the same for both
runs. Source-built Blood supplied bgrep 0.1.9, bjq 0.1.2 and bbench
0.1.0. The Mac was unpinned. Both final one-second [idle readings](results/load.txt)
exceeded 85% before each comparison. No Lean builds ran during timing.
These checks cannot exclude activity during the runs. Small differences
on unchanged workloads illustrate the variation.

The process harness rotates the control, challenger, Blood and the
reference through 16 rounds per workload. Bbench uses ten measurements
per command. Each bbench table gives the original three-way comparison
first. The last three columns show a separate four-way control run
including the previous executable. Only the original run determines the
bbench score. All reported times are medians in milliseconds. The
threshold uses unrounded Blood / challenger ratios on every workload.

## M4 incumbent

The challenger reached at least 2× on **1/20 process workloads**
(1.469× geometric mean) and **0/12 bbench tasks** (1.392×).
Only `dense_count` passed. For the process harness the two parallel
directory searches needed about 14.864 ms for `pub fn` and 14.797 ms
for `VM_MAX_BYTES` to meet the target. They took 20.241 and 18.912 ms.
The bbench task named `compiler` uses a single worker. Its parallel
counterpart is `code`.

See the [executables](results/plain/host.txt), [process order](results/plain/samples.csv),
[bbench](results/plain/bbench/samples.jsonl) and [four-way control](results/with-main/samples.jsonl).

| Process workload | M4 ms | Challenger ms | Blood ms | Blood / challenger |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.611 | 11.481 | 22.795 | 1.985× |
| `dev_names` | 11.696 | 11.456 | 9.757 | 0.852× |
| `arch_count` | 10.973 | 10.976 | 9.492 | 0.865× |
| `lib_count` | 7.196 | 7.334 | 12.306 | 1.678× |
| `edge_lines` | 15.704 | 15.754 | 23.252 | 1.476× |
| `dense_count` | 15.486 | 15.728 | 77.044 | 4.899× |
| `error_count` | 4.745 | 4.872 | 6.166 | 1.266× |
| `big_packages` | 8.396 | 8.405 | 10.109 | 1.203× |
| `package_fields` | 9.455 | 9.299 | 12.854 | 1.382× |
| `sections` | 8.445 | 8.494 | 10.890 | 1.282× |
| `slow_nodes` | 10.048 | 10.230 | 12.356 | 1.208× |
| `sensor_fields` | 11.296 | 11.232 | 14.962 | 1.332× |
| `log_regex` | 13.113 | 12.804 | 15.212 | 1.188× |
| `array_filter` | 9.071 | 9.500 | 17.020 | 1.792× |
| `log_count` | 11.571 | 11.558 | 15.541 | 1.345× |
| `json_levels` | 9.474 | 9.539 | 18.100 | 1.898× |
| `json_select` | 9.691 | 9.863 | 18.946 | 1.921× |
| `tiny_files` | 88.456 | 88.424 | 105.573 | 1.194× |
| `compiler` | 20.295 | 20.241 | 29.729 | 1.469× |
| `rare` | 18.873 | 18.912 | 29.593 | 1.565× |

| bbench task | Sink | Challenger ms | Blood ms | Blood / challenger | Control m4 ms | Control challenger ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.396 | 14.456 | 1.166× | 12.393 | 12.332 | 14.613 |
| `jq_array` | pipe | 9.130 | 16.241 | 1.779× | 8.803 | 9.037 | 16.415 |
| `jq_levels` | pipe | 9.288 | 17.643 | 1.900× | 9.020 | 9.017 | 17.105 |
| `jq_select` | pipe | 9.343 | 18.401 | 1.970× | 9.247 | 9.299 | 18.746 |
| `regex_count` | null | 11.242 | 15.725 | 1.399× | 11.332 | 11.563 | 14.498 |
| `error_latency` | null | 9.125 | 9.177 | 1.006× | 9.562 | 9.128 | 9.229 |
| `literal` | pipe | 5.436 | 6.847 | 1.260× | 6.338 | 6.554 | 8.520 |
| `tree` | null | 88.031 | 101.226 | 1.150× | 86.445 | 87.483 | 105.410 |
| `compiler` | pipe | 50.132 | 45.883 | 0.915× | 49.680 | 49.758 | 45.396 |
| `code` | null | 19.218 | 28.404 | 1.478× | 19.275 | 19.485 | 28.487 |
| `name` | null | 18.257 | 29.153 | 1.597× | 18.420 | 18.870 | 29.102 |
| `rare` | null | 18.269 | 28.413 | 1.555× | 19.832 | 18.636 | 28.197 |

## Reviewed main port

The separate run reached at least 2× on **2/20 process workloads**
(1.471× geometric mean) and **0/12 bbench tasks** (1.372×).
`dependencies` and `dense_count` passed. No parallel directory command
passed. The [original Apple port](../baseline.py) of `c024b2c` matches
its archived executable hash. Fetched upstream `ce0be1b` contains the
Linux directory and x86 code and was not run natively on this Mac.

See the [executables](results/main-port/plain/host.txt),
[process order](results/main-port/plain/samples.csv),
[bbench](results/main-port/plain/bbench/samples.jsonl) and
[four-way control](results/main-port/with-main/samples.jsonl).

| Process workload | Main port ms | Challenger ms | Blood ms | Blood / challenger |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.581 | 11.716 | 23.640 | 2.018× |
| `dev_names` | 11.596 | 11.628 | 10.544 | 0.907× |
| `arch_count` | 11.276 | 11.315 | 10.113 | 0.894× |
| `lib_count` | 10.906 | 7.832 | 12.683 | 1.619× |
| `edge_lines` | 15.637 | 15.593 | 23.187 | 1.487× |
| `dense_count` | 15.515 | 15.626 | 77.137 | 4.937× |
| `error_count` | 8.505 | 4.887 | 6.006 | 1.229× |
| `big_packages` | 8.683 | 8.732 | 10.477 | 1.200× |
| `package_fields` | 9.289 | 9.349 | 12.894 | 1.379× |
| `sections` | 8.345 | 8.393 | 10.788 | 1.285× |
| `slow_nodes` | 10.178 | 9.954 | 11.939 | 1.199× |
| `sensor_fields` | 10.847 | 11.137 | 14.422 | 1.295× |
| `log_regex` | 12.837 | 13.008 | 15.466 | 1.189× |
| `array_filter` | 9.335 | 9.409 | 16.877 | 1.794× |
| `log_count` | 11.971 | 11.724 | 15.614 | 1.332× |
| `json_levels` | 9.544 | 9.653 | 17.914 | 1.856× |
| `json_select` | 9.925 | 9.700 | 18.987 | 1.957× |
| `tiny_files` | 87.509 | 87.596 | 104.460 | 1.193× |
| `compiler` | 27.434 | 19.920 | 29.577 | 1.485× |
| `rare` | 26.495 | 18.937 | 29.450 | 1.555× |

| bbench task | Sink | Challenger ms | Blood ms | Blood / challenger | Control main port ms | Control challenger ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.357 | 14.620 | 1.183× | 12.278 | 12.397 | 14.452 |
| `jq_array` | pipe | 9.160 | 16.224 | 1.771× | 8.677 | 8.995 | 16.211 |
| `jq_levels` | pipe | 9.294 | 17.491 | 1.882× | 9.042 | 9.193 | 17.471 |
| `jq_select` | pipe | 9.286 | 18.512 | 1.993× | 9.432 | 9.301 | 18.410 |
| `regex_count` | null | 12.111 | 16.285 | 1.345× | 11.425 | 11.478 | 15.043 |
| `error_latency` | null | 9.613 | 9.547 | 0.993× | 9.511 | 9.218 | 9.256 |
| `literal` | pipe | 5.450 | 6.804 | 1.249× | 9.604 | 6.100 | 7.327 |
| `tree` | null | 88.107 | 102.376 | 1.162× | 85.521 | 86.085 | 104.909 |
| `compiler` | pipe | 49.635 | 45.427 | 0.915× | 49.482 | 49.570 | 45.547 |
| `code` | null | 19.255 | 28.197 | 1.464× | 26.594 | 19.778 | 28.662 |
| `name` | null | 18.907 | 28.504 | 1.508× | 26.177 | 19.881 | 28.773 |
| `rare` | null | 19.513 | 28.264 | 1.448× | 25.720 | 18.507 | 28.877 |
