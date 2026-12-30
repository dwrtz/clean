# Fresh Apple M4 results

Each tool was frozen once before the holdout seed was drawn. The speed vote is relative to the prior Apple tools. The 2× goal uses source-built Blood.

## cgrep PROMOTE

    Workload          Base ms Trial ms    Wall     CPU  Wins
    sparse              5.111    3.647   1.388x   1.454x 24/24
    dense               4.893    3.917   1.264x   1.293x 24/24
    repeat              5.555    5.252   1.060x   1.064x 20/24
    long                3.513    2.651   1.356x   1.439x 24/24
    Overall 1.260x wall, 1.302x CPU, 1.060x worst, 92/96 wins, PROMOTE

## cjq PROMOTE

    Workload          Base ms Trial ms    Wall     CPU  Wins
    selected            7.582    4.464   1.678x   1.780x 24/24
    fields              9.027    5.889   1.489x   1.592x 24/24
    latency             7.224    4.931   1.502x   1.568x 24/24
    levels              7.580    4.635   1.633x   1.739x 24/24
    Overall 1.573x wall, 1.668x CPU, 1.489x worst, 96/96 wins, PROMOTE

## Public search and verification cost


| Plan | Control / grep | Control / JSON | Header proof s |
| --- | ---: | ---: | ---: |
| ends | 0.976× | 1.633× | 5.544 |
| inner | 0.574× | 1.493× | 5.464 |
| single | 0.829× | 1.349× | 5.491 |
| wide | 0.988× | 1.551× | 5.496 |
| packed | 0.933× | 1.644× | 5.494 |
| paired | 1.348× | 1.466× | 5.573 |
| split | 1.537× | 1.408× | 5.495 |

The frozen pair uses split for grep and packed for JSON. Full verification took 54.515 s.

The gap is the fastest verified median divided by the fastest test-passing median minus one, across the seven proposals on each public task. All passed the query contract. The combined pair alone repeated the entire project proof.

| Task | Fastest | Tested ms | Verified ms | Gap |
| --- | ---: | ---: | ---: | ---: |
| dev_names | split | 7.277 | 7.277 | 0.00% |
| arch_count | split | 6.888 | 6.888 | 0.00% |
| description | split | 9.157 | 9.157 | 0.00% |
| absent_lines | split | 6.630 | 6.630 | 0.00% |
| big_packages | packed | 4.308 | 4.308 | 0.00% |
| package_fields | ends | 5.640 | 5.640 | 0.00% |
| slow_nodes | ends | 6.499 | 6.499 | 0.00% |
| json_select | split | 5.640 | 5.640 | 0.00% |

## Separate diagnostics

The independent 192 MiB read loop achieved a median 63.71 GB/s. The query columns are millions of retired instructions and cycles, then input GB/s inside the instrumented CLI. These are diagnostic runs only.

| Task | M4 inst | Trial inst | M4 cycles | Trial cycles | Trial GB/s |
| --- | ---: | ---: | ---: | ---: | ---: |
| dev_names | 90.63 | 60.57 | 36.23 | 18.97 | 8.63 |
| arch_count | 92.51 | 61.50 | 38.00 | 21.19 | 10.38 |
| description | 93.33 | 73.74 | 34.97 | 29.14 | 7.83 |
| absent_lines | 86.39 | 56.37 | 33.43 | 17.37 | 13.17 |
| big_packages | 119.70 | 38.63 | 25.80 | 10.84 | 3.53 |
| package_fields | 127.72 | 47.71 | 28.11 | 14.26 | 2.74 |
| slow_nodes | 174.71 | 70.99 | 31.56 | 18.80 | 2.97 |
| json_select | 161.12 | 73.58 | 29.36 | 13.43 | 4.38 |

### Directory access on the public compiler tree


| Mode | Workspace ms | Host ms |
| --- | ---: | ---: |
| walk | 5.102 | 5.030 |
| open | 26.922 | 26.795 |
| blood | 44.593 | 44.564 |
| read | 36.467 | 36.117 |
| m4 | 49.643 | 48.860 |
| bulk-walk | 7.274 | 7.113 |
| map-touch | 38.682 | 38.178 |
| bulk-open | 28.808 | 28.588 |
| path | 36.690 | 36.225 |
| bulk-read | 38.044 | 38.349 |
| pread | 35.838 | 35.857 |
| bulk-sized | 37.217 | 37.258 |

## Review main with Apple adapters

All times are process medians in ms. The budget is half the corresponding Blood median. A check mark means the raw speedup reaches 2× before rounding.

### 20-workload process harness

Faster on 20/20, at least 2× on 8/20, geometric mean 1.869×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dependencies | pipe | 11.251 | 11.165 | 22.900 | 11.450 | 2.051× | ✓ |
| dev_names | pipe | 11.209 | 7.402 | 9.716 | 4.858 | 1.312× | – |
| arch_count | pipe | 11.410 | 7.806 | 10.700 | 5.350 | 1.371× | – |
| lib_count | pipe | 11.630 | 7.855 | 13.108 | 6.554 | 1.669× | – |
| edge_lines | pipe | 15.915 | 15.970 | 23.441 | 11.720 | 1.468× | – |
| dense_count | pipe | 15.741 | 16.033 | 77.587 | 38.793 | 4.839× | ✓ |
| error_count | pipe | 9.011 | 5.085 | 6.688 | 3.344 | 1.315× | – |
| big_packages | pipe | 8.437 | 4.850 | 10.316 | 5.158 | 2.127× | ✓ |
| package_fields | pipe | 9.463 | 6.038 | 13.314 | 6.657 | 2.205× | ✓ |
| sections | pipe | 8.547 | 4.802 | 10.949 | 5.475 | 2.280× | ✓ |
| slow_nodes | pipe | 10.289 | 6.982 | 12.517 | 6.259 | 1.793× | – |
| sensor_fields | pipe | 11.107 | 7.964 | 14.605 | 7.303 | 1.834× | – |
| log_regex | pipe | 13.537 | 13.530 | 15.384 | 7.692 | 1.137× | – |
| array_filter | pipe | 9.523 | 5.482 | 17.128 | 8.564 | 3.124× | ✓ |
| log_count | pipe | 12.515 | 11.975 | 16.151 | 8.075 | 1.349× | – |
| json_levels | pipe | 9.687 | 5.857 | 18.000 | 9.000 | 3.073× | ✓ |
| json_select | pipe | 9.936 | 5.965 | 19.352 | 9.676 | 3.244× | ✓ |
| tiny_files | pipe | 96.857 | 97.519 | 118.417 | 59.208 | 1.214× | – |
| compiler | pipe | 29.511 | 22.443 | 33.183 | 16.592 | 1.479× | – |
| rare | pipe | 28.921 | 21.684 | 33.738 | 16.869 | 1.556× | – |

The 12 bbench tasks overlap with the process harness. Control times come from the additional four-way run. The trial, Blood and budget use the original three-way run.

### 12-task bbench suite

Faster on 10/12, at least 2× on 3/12, geometric mean 1.594×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grep_regex | pipe | 13.175 | 12.904 | 15.044 | 7.522 | 1.166× | – |
| jq_array | pipe | 8.966 | 5.361 | 16.427 | 8.214 | 3.064× | ✓ |
| jq_levels | pipe | 9.352 | 5.622 | 17.819 | 8.910 | 3.170× | ✓ |
| jq_select | pipe | 9.433 | 5.484 | 19.163 | 9.582 | 3.494× | ✓ |
| regex_count | null | 11.955 | 11.733 | 16.664 | 8.332 | 1.420× | – |
| error_latency | null | 9.511 | 10.385 | 9.921 | 4.961 | 0.955× | – |
| literal | pipe | 9.156 | 5.741 | 7.597 | 3.798 | 1.323× | – |
| tree | null | 94.976 | 96.930 | 117.202 | 58.601 | 1.209× | – |
| compiler | pipe | 51.775 | 52.393 | 48.421 | 24.210 | 0.924× | – |
| code | null | 28.138 | 21.563 | 31.847 | 15.923 | 1.477× | – |
| name | null | 28.079 | 21.599 | 32.429 | 16.214 | 1.501× | – |
| rare | null | 28.115 | 20.923 | 32.090 | 16.045 | 1.534× | – |

The simultaneous four-way bbench comparison serves as a cross-check.

### With control in the same bbench run

Faster on 10/12, at least 2× on 3/12, geometric mean 1.583×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grep_regex | pipe | 13.175 | 12.742 | 15.441 | 7.721 | 1.212× | – |
| jq_array | pipe | 8.966 | 5.361 | 16.744 | 8.372 | 3.123× | ✓ |
| jq_levels | pipe | 9.352 | 5.438 | 18.074 | 9.037 | 3.324× | ✓ |
| jq_select | pipe | 9.433 | 5.431 | 18.634 | 9.317 | 3.431× | ✓ |
| regex_count | null | 11.955 | 12.214 | 15.343 | 7.672 | 1.256× | – |
| error_latency | null | 9.511 | 10.218 | 9.982 | 4.991 | 0.977× | – |
| literal | pipe | 9.156 | 6.377 | 7.288 | 3.644 | 1.143× | – |
| tree | null | 94.976 | 96.512 | 118.180 | 59.090 | 1.225× | – |
| compiler | pipe | 51.775 | 52.143 | 48.078 | 24.039 | 0.922× | – |
| code | null | 28.138 | 21.553 | 31.700 | 15.850 | 1.471× | – |
| name | null | 28.079 | 20.593 | 31.387 | 15.694 | 1.524× | – |
| rare | null | 28.115 | 19.761 | 31.868 | 15.934 | 1.613× | – |

## M4 incumbent

All times are process medians in ms. The budget is half the corresponding Blood median. A check mark means the raw speedup reaches 2× before rounding.

### 20-workload process harness

Faster on 20/20, at least 2× on 7/20, geometric mean 1.850×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dependencies | pipe | 11.181 | 11.558 | 23.586 | 11.793 | 2.041× | ✓ |
| dev_names | pipe | 11.302 | 7.073 | 9.584 | 4.792 | 1.355× | – |
| arch_count | pipe | 11.672 | 8.311 | 10.886 | 5.443 | 1.310× | – |
| lib_count | pipe | 7.461 | 7.832 | 13.920 | 6.960 | 1.777× | – |
| edge_lines | pipe | 16.063 | 16.039 | 23.476 | 11.738 | 1.464× | – |
| dense_count | pipe | 16.094 | 15.910 | 77.681 | 38.841 | 4.882× | ✓ |
| error_count | pipe | 5.663 | 5.444 | 6.506 | 3.253 | 1.195× | – |
| big_packages | pipe | 8.472 | 4.989 | 10.456 | 5.228 | 2.096× | ✓ |
| package_fields | pipe | 9.500 | 6.218 | 13.306 | 6.653 | 2.140× | ✓ |
| sections | pipe | 8.618 | 5.735 | 11.216 | 5.608 | 1.956× | – |
| slow_nodes | pipe | 10.156 | 7.079 | 12.318 | 6.159 | 1.740× | – |
| sensor_fields | pipe | 11.232 | 8.032 | 14.789 | 7.395 | 1.841× | – |
| log_regex | pipe | 13.850 | 13.385 | 16.107 | 8.053 | 1.203× | – |
| array_filter | pipe | 9.617 | 5.588 | 17.227 | 8.613 | 3.083× | ✓ |
| log_count | pipe | 12.566 | 12.209 | 16.432 | 8.216 | 1.346× | – |
| json_levels | pipe | 9.840 | 5.975 | 18.191 | 9.095 | 3.044× | ✓ |
| json_select | pipe | 9.786 | 5.913 | 19.544 | 9.772 | 3.305× | ✓ |
| tiny_files | pipe | 96.706 | 96.867 | 118.712 | 59.356 | 1.226× | – |
| compiler | pipe | 22.259 | 22.053 | 33.518 | 16.759 | 1.520× | – |
| rare | pipe | 21.449 | 21.701 | 33.075 | 16.537 | 1.524× | – |

The 12 bbench tasks overlap with the process harness. Control times come from the additional four-way run. The trial, Blood and budget use the original three-way run.

### 12-task bbench suite

Faster on 10/12, at least 2× on 3/12, geometric mean 1.563×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grep_regex | pipe | 13.139 | 13.109 | 15.649 | 7.825 | 1.194× | – |
| jq_array | pipe | 8.900 | 5.346 | 16.688 | 8.344 | 3.121× | ✓ |
| jq_levels | pipe | 9.425 | 5.496 | 18.216 | 9.108 | 3.314× | ✓ |
| jq_select | pipe | 9.438 | 5.613 | 18.561 | 9.281 | 3.307× | ✓ |
| regex_count | null | 11.999 | 11.715 | 15.540 | 7.770 | 1.327× | – |
| error_latency | null | 10.437 | 10.171 | 9.950 | 4.975 | 0.978× | – |
| literal | pipe | 6.001 | 6.154 | 7.220 | 3.610 | 1.173× | – |
| tree | null | 96.149 | 96.837 | 116.292 | 58.146 | 1.201× | – |
| compiler | pipe | 52.146 | 52.343 | 47.865 | 23.933 | 0.914× | – |
| code | null | 21.104 | 21.725 | 32.559 | 16.280 | 1.499× | – |
| name | null | 20.918 | 20.870 | 32.380 | 16.190 | 1.551× | – |
| rare | null | 21.444 | 23.715 | 31.735 | 15.867 | 1.338× | – |

The simultaneous four-way bbench comparison serves as a cross-check.

### With control in the same bbench run

Faster on 11/12, at least 2× on 3/12, geometric mean 1.535×.

| Task | Sink | Control | Trial | Blood | Budget | Blood / trial | 2× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grep_regex | pipe | 13.139 | 13.077 | 15.649 | 7.825 | 1.197× | – |
| jq_array | pipe | 8.900 | 5.447 | 17.043 | 8.522 | 3.129× | ✓ |
| jq_levels | pipe | 9.425 | 8.216 | 17.551 | 8.775 | 2.136× | ✓ |
| jq_select | pipe | 9.438 | 5.482 | 19.127 | 9.564 | 3.489× | ✓ |
| regex_count | null | 11.999 | 11.723 | 15.656 | 7.828 | 1.336× | – |
| error_latency | null | 10.437 | 9.817 | 9.919 | 4.959 | 1.010× | – |
| literal | pipe | 6.001 | 6.248 | 7.882 | 3.941 | 1.262× | – |
| tree | null | 96.149 | 97.431 | 115.904 | 57.952 | 1.190× | – |
| compiler | pipe | 52.146 | 51.895 | 48.330 | 24.165 | 0.931× | – |
| code | null | 21.104 | 21.293 | 31.727 | 15.864 | 1.490× | – |
| name | null | 20.918 | 21.283 | 32.084 | 16.042 | 1.508× | – |
| rare | null | 21.444 | 22.358 | 32.286 | 16.143 | 1.444× | – |
