# First Blood run

Before the first run, CPU samples were 92.10% and 92.48% idle.
Both harnesses and the extra four-way control recorded complete
samples. The parent shell tried to read the end of the modified
wrapper as an extra command and exited unsuccessfully. The
[completed repeat](../README.md) supplies the reported score.
The two runs used the same executables. This first run reached
2× on **2/20** process tasks (geometric mean **1.412×**) and
**1/12** bbench tasks (geometric mean **1.256×**).

| Process workload | Previous ms | Winner ms | Blood ms | Blood / winner |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 12.382 | 12.547 | 25.196 | 2.008× |
| `dev_names` | 12.805 | 12.547 | 12.183 | 0.971× |
| `arch_count` | 13.067 | 13.431 | 12.525 | 0.933× |
| `lib_count` | 9.292 | 10.618 | 15.060 | 1.418× |
| `edge_lines` | 17.076 | 17.332 | 25.390 | 1.465× |
| `dense_count` | 16.894 | 16.684 | 79.294 | 4.753× |
| `error_count` | 10.240 | 7.023 | 9.285 | 1.322× |
| `big_packages` | 9.025 | 9.068 | 10.836 | 1.195× |
| `package_fields` | 10.393 | 10.380 | 14.675 | 1.414× |
| `sections` | 8.838 | 8.876 | 11.460 | 1.291× |
| `slow_nodes` | 10.417 | 10.491 | 12.583 | 1.199× |
| `sensor_fields` | 11.276 | 11.558 | 15.926 | 1.378× |
| `log_regex` | 13.746 | 13.887 | 16.123 | 1.161× |
| `array_filter` | 9.794 | 9.723 | 17.477 | 1.798× |
| `log_count` | 12.622 | 13.141 | 15.424 | 1.174× |
| `json_levels` | 9.703 | 9.660 | 18.111 | 1.875× |
| `json_select` | 9.812 | 9.914 | 19.367 | 1.953× |
| `tiny_files` | 89.902 | 89.938 | 104.127 | 1.158× |
| `compiler` | 27.770 | 27.729 | 29.217 | 1.054× |
| `rare` | 27.972 | 27.901 | 29.617 | 1.061× |

| bbench task | Sink | Winner ms | Blood ms | Blood / winner | Control previous ms | Control winner ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.008 | 14.834 | 1.140× | 12.944 | 12.769 | 14.947 |
| `jq_array` | pipe | 9.169 | 16.679 | 1.819× | 8.948 | 9.067 | 16.613 |
| `jq_levels` | pipe | 9.099 | 17.570 | 1.931× | 9.083 | 9.275 | 17.866 |
| `jq_select` | pipe | 9.454 | 19.008 | 2.011× | 9.290 | 9.496 | 18.867 |
| `regex_count` | null | 11.754 | 15.516 | 1.320× | 11.924 | 11.840 | 15.620 |
| `error_latency` | null | 9.746 | 9.751 | 1.000× | 10.363 | 10.705 | 10.926 |
| `literal` | pipe | 5.483 | 6.764 | 1.234× | 9.459 | 6.335 | 6.974 |
| `tree` | null | 88.745 | 103.330 | 1.164× | 88.174 | 90.458 | 100.661 |
| `compiler` | pipe | 51.349 | 47.238 | 0.920× | 52.979 | 52.559 | 49.449 |
| `code` | null | 28.463 | 29.148 | 1.024× | 32.411 | 32.689 | 32.417 |
| `name` | null | 31.615 | 32.588 | 1.031× | 36.110 | 35.876 | 37.362 |
| `rare` | null | 31.593 | 32.839 | 1.039× | 31.933 | 31.935 | 33.821 |
