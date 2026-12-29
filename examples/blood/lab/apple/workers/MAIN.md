# Reviewed main on Apple Silicon

This second run changes only the control executable in the
[directory experiment](README.md). The [Apple adapter](../baseline.py)
uses `c024b2c1791406b258f1dffff4f79542be2b871e` and the Darwin walker,
NEON primitives and libc shims from this branch. Its SHA-256 matches
the [original Apple baseline](../plain/host.txt) exactly. The
[frozen challenger](results/holdout/freeze.json), cjq, source-built
Blood, reference tools and harnesses match the [production comparison](results/plain/host.txt).
The [host](results/host.txt) was 90.81% and 90.00% idle in the two
preceding samples. All results below were measured afresh.

The challenger won all 16 pairs against the reviewed port on each of
the two parallel numbered process searches. Both used more CPU.
This is a public benchmark, independent of the confirmation vote.
The newer Linux-specific `origin/main` at `ce0be1b` could not run here.

## Process harness

The [16 balanced rounds](results/main-port/plain/samples.csv) with
drained pipes gave **2/20 at 2×**, geometric mean **1.437×**.

| Process workload | Main port ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 10.719 | 11.058 | 22.924 | 2.073× |
| `dev_names` | 11.456 | 11.373 | 9.960 | 0.876× |
| `arch_count` | 11.762 | 11.587 | 10.599 | 0.915× |
| `lib_count` | 11.439 | 7.968 | 13.153 | 1.651× |
| `edge_lines` | 15.796 | 15.876 | 23.419 | 1.475× |
| `dense_count` | 15.826 | 15.839 | 77.753 | 4.909× |
| `error_count` | 8.789 | 5.455 | 6.693 | 1.227× |
| `big_packages` | 8.539 | 8.598 | 10.434 | 1.213× |
| `package_fields` | 9.485 | 9.651 | 13.343 | 1.383× |
| `sections` | 8.659 | 8.664 | 11.192 | 1.292× |
| `slow_nodes` | 10.048 | 10.102 | 12.289 | 1.216× |
| `sensor_fields` | 10.973 | 11.124 | 14.759 | 1.327× |
| `log_regex` | 13.202 | 13.163 | 15.061 | 1.144× |
| `array_filter` | 9.313 | 9.357 | 16.797 | 1.795× |
| `log_count` | 11.755 | 11.820 | 15.123 | 1.280× |
| `json_levels` | 9.398 | 9.397 | 17.604 | 1.874× |
| `json_select` | 9.475 | 9.548 | 18.844 | 1.974× |
| `tiny_files` | 87.830 | 88.450 | 105.036 | 1.188× |
| `compiler` | 27.082 | 25.023 | 29.533 | 1.180× |
| `rare` | 26.773 | 24.424 | 29.800 | 1.220× |

## bbench

The [three-program repeat](results/main-port/plain/bbench/samples.jsonl)
gave **0/12 at 2×**, geometric mean **1.304×**. The unchanged
`jq_select` ratio moved from 2.014× in the first run to 1.989× in
this repeat. The last three columns come from the separate
[four-way control](results/main-port/with-main/samples.jsonl).
The main port participated only in that control and the process harness.
The tables use the original order, limits, strict mode, output checks
and destinations. The two suites overlap.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control main port ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.431 | 14.299 | 1.150× | 12.587 | 12.635 | 14.516 |
| `jq_array` | pipe | 8.991 | 16.276 | 1.810× | 8.932 | 9.017 | 16.188 |
| `jq_levels` | pipe | 9.027 | 17.200 | 1.905× | 9.046 | 9.167 | 17.381 |
| `jq_select` | pipe | 9.223 | 18.350 | 1.989× | 8.984 | 9.152 | 18.208 |
| `regex_count` | null | 11.289 | 14.629 | 1.296× | 11.090 | 11.213 | 14.527 |
| `error_latency` | null | 9.250 | 9.184 | 0.993× | 9.500 | 9.611 | 9.458 |
| `literal` | pipe | 5.539 | 6.995 | 1.263× | 9.004 | 5.409 | 6.840 |
| `tree` | null | 87.907 | 105.189 | 1.197× | 87.254 | 87.117 | 105.125 |
| `compiler` | pipe | 49.563 | 45.251 | 0.913× | 49.248 | 49.511 | 45.206 |
| `code` | null | 24.320 | 28.883 | 1.188× | 25.739 | 23.722 | 28.773 |
| `name` | null | 23.897 | 28.924 | 1.210× | 25.861 | 23.999 | 28.481 |
| `rare` | null | 23.847 | 28.536 | 1.197× | 25.714 | 23.989 | 29.337 |
