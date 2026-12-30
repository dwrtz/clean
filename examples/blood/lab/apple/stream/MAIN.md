# Streaming comparison with the reviewed main port

This second M4 run on 2026-12-30 pairs the same batch trial with the
arm64 port of local `main` at `c024b2c` and source-built Blood.
The [binary hashes](results/main-port/plain/host.txt) match the
[original port](../plain/host.txt) and the [frozen trial](results/holdout/freeze.json).
Fetched `origin/main` at `ce0be1b` includes the Linux experiment, uses
x86 intrinsics and expects Linux directory records. It cannot serve as
a native arm64 control. No Linux results are included here.

The trial reached 2× on **1/20 process workloads** (1.416× geometric
mean) and **1/12 bbench tasks** (1.271×). The only passes were
`dense_count` and `jq_select`, both on unaffected paths. None of the
directory tasks reached 2×. The [production comparison and methods](README.md#direct-blood-comparison)
are separate. These timings do not enter the promotion decision.
The last [idle samples](results/host.txt) before this run were 88.26%
and 88.70%. No cores were pinned.

## Process harness

The [16 balanced rounds](results/main-port/plain/samples.csv) favored
the batch trial over the port in all 16 pairs for both `compiler` and
`rare`. Their median CPU times rose from 128.008 to 134.748 ms and
from 132.029 to 135.689 ms respectively.

| Process workload | Main port ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 12.562 | 12.497 | 24.854 | 1.989× |
| `dev_names` | 12.631 | 12.829 | 11.519 | 0.898× |
| `arch_count` | 12.857 | 12.773 | 11.594 | 0.908× |
| `lib_count` | 12.688 | 9.642 | 15.019 | 1.558× |
| `edge_lines` | 16.889 | 16.966 | 24.874 | 1.466× |
| `dense_count` | 16.643 | 16.653 | 78.349 | 4.705× |
| `error_count` | 9.857 | 6.642 | 7.434 | 1.119× |
| `big_packages` | 8.810 | 9.019 | 10.994 | 1.219× |
| `package_fields` | 10.028 | 10.060 | 14.632 | 1.454× |
| `sections` | 8.887 | 9.042 | 12.179 | 1.347× |
| `slow_nodes` | 10.568 | 10.725 | 13.225 | 1.233× |
| `sensor_fields` | 11.565 | 11.649 | 16.038 | 1.377× |
| `log_regex` | 14.532 | 14.495 | 16.876 | 1.164× |
| `array_filter` | 9.773 | 9.893 | 17.384 | 1.757× |
| `log_count` | 12.800 | 12.635 | 16.394 | 1.297× |
| `json_levels` | 9.871 | 9.863 | 18.471 | 1.873× |
| `json_select` | 9.731 | 9.937 | 19.045 | 1.917× |
| `tiny_files` | 87.751 | 88.203 | 98.040 | 1.112× |
| `compiler` | 27.273 | 25.820 | 28.602 | 1.108× |
| `rare` | 27.791 | 25.422 | 28.844 | 1.135× |

## bbench

[Original tasks](results/main-port/plain/bbench/samples.jsonl) keep
their output destinations. The last three columns come from the
[extra four-program run](results/main-port/with-main/samples.jsonl).

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control main port ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.041 | 15.306 | 1.174× | 12.890 | 12.998 | 15.207 |
| `jq_array` | pipe | 9.182 | 16.964 | 1.848× | 8.985 | 9.051 | 16.220 |
| `jq_levels` | pipe | 9.233 | 17.888 | 1.937× | 8.966 | 9.263 | 17.460 |
| `jq_select` | pipe | 9.383 | 18.846 | 2.009× | 9.141 | 9.459 | 18.911 |
| `regex_count` | null | 12.006 | 15.672 | 1.305× | 12.264 | 12.247 | 15.898 |
| `error_latency` | null | 10.114 | 10.587 | 1.047× | 10.415 | 10.365 | 10.946 |
| `literal` | pipe | 6.483 | 7.563 | 1.167× | 10.011 | 6.785 | 7.925 |
| `tree` | null | 88.472 | 95.344 | 1.078× | 87.872 | 88.949 | 96.544 |
| `compiler` | pipe | 51.236 | 47.129 | 0.920× | 51.031 | 51.343 | 47.405 |
| `code` | null | 24.570 | 26.930 | 1.096× | 26.475 | 24.510 | 27.292 |
| `name` | null | 24.915 | 27.361 | 1.098× | 27.277 | 25.372 | 28.403 |
| `rare` | null | 25.179 | 27.803 | 1.104× | 26.772 | 25.006 | 28.208 |
