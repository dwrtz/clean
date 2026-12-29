# Five-byte CLI trial against Blood

**KEEP the production dispatch.** The [fresh process holdout](../../../five/README.md#whole-command-confirmation)
found a sparse-log regression. These tables measure the trial at
`840c44c` for diagnosis. Its binary matches the [frozen challenger](../../../five/results/apple/cli-freeze.json).
The [prior production binary](../fused/plain/host.txt) matches the
incumbent in that holdout. The main column below is the older
[Apple port of c024b2c](../baseline.py). The three builds are distinct.

The unfiltered NEON loop cut the median of `error_count` from 8.82 ms
on main to 7.60 ms, winning 14/16 pairs. Blood took 7.25 ms. The
other affected task, `literal`, also fell short of Blood. Both run
`-j1 -c ERROR`. The two-piece `error_latency` uses a different scanner.
The fixed files were seen during development. They had no vote in
either confirmation. Compare medians only within the same run.

## Protocol

* [Host and digests](plain/host.txt) identify the M4 run on Darwin
  arm64 with Apple Clang 21.0.0 at `-O3`. The final two CPU samples
  before the suites showed 93.62% and 90.59% idle. No builds or Lean
  jobs ran concurrently. There was no affinity or load enforcement.
* All commands launched fresh processes. CLean used `--strict-fast`
  and the original worker limits. Blood used the existing source
  builds with caching disabled. No index, saved list, grouped query
  or persistent search cache was used. File pages can be warm.
* The [20-workload harness](plain/samples.csv) used two warmups and
  16 balanced rounds with drained pipes. The [original bbench suite](plain/bbench/samples.jsonl)
  used three warmups and ten samples for each of Blood, CLean and the
  stock tool. Outputs matched, with tree results sorted for comparison.
  The [additional bbench control](with-main/samples.jsonl) included main.
  The three control columns come from that separate run.
* Scores use unrounded wall medians. A ratio above one favors the trial.
  The suites overlap. They have separate scores.

## Process harness

**2/20** reached 2×, with a geometric mean of **1.400×**.
Both passes, `dependencies` and `dense_count`, use unchanged paths.

| Process workload | Main port ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 11.699 | 11.455 | 23.548 | 2.056× |
| `dev_names` | 11.428 | 11.861 | 10.698 | 0.902× |
| `arch_count` | 11.541 | 11.389 | 10.307 | 0.905× |
| `lib_count` | 11.863 | 8.017 | 13.960 | 1.741× |
| `edge_lines` | 15.822 | 15.695 | 23.480 | 1.496× |
| `dense_count` | 16.107 | 16.099 | 77.809 | 4.833× |
| `error_count` | 8.822 | 7.601 | 7.254 | 0.954× |
| `big_packages` | 8.449 | 8.540 | 10.421 | 1.220× |
| `package_fields` | 9.471 | 9.610 | 13.267 | 1.381× |
| `sections` | 8.554 | 8.568 | 11.150 | 1.301× |
| `slow_nodes` | 10.449 | 10.526 | 12.556 | 1.193× |
| `sensor_fields` | 11.195 | 11.242 | 14.701 | 1.308× |
| `log_regex` | 13.721 | 13.615 | 15.982 | 1.174× |
| `array_filter` | 9.310 | 9.540 | 17.071 | 1.789× |
| `log_count` | 12.548 | 12.588 | 16.416 | 1.304× |
| `json_levels` | 9.682 | 9.851 | 18.456 | 1.874× |
| `json_select` | 9.625 | 9.694 | 19.265 | 1.987× |
| `tiny_files` | 78.992 | 80.555 | 89.800 | 1.115× |
| `compiler` | 25.636 | 25.431 | 26.014 | 1.023× |
| `rare` | 24.822 | 25.138 | 26.309 | 1.047× |

## bbench

**0/12** reached 2×, with a geometric mean of **1.223×**.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control main ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 13.057 | 15.636 | 1.198× | 12.409 | 12.617 | 15.103 |
| `jq_array` | pipe | 9.106 | 17.295 | 1.899× | 8.869 | 9.143 | 16.629 |
| `jq_levels` | pipe | 9.139 | 17.436 | 1.908× | 9.048 | 9.175 | 17.665 |
| `jq_select` | pipe | 9.537 | 18.957 | 1.988× | 9.297 | 9.596 | 19.114 |
| `regex_count` | null | 11.834 | 15.522 | 1.312× | 12.075 | 12.055 | 15.671 |
| `error_latency` | null | 10.111 | 9.329 | 0.923× | 10.313 | 9.940 | 10.643 |
| `literal` | pipe | 8.221 | 8.051 | 0.979× | 9.159 | 7.483 | 7.114 |
| `tree` | null | 79.493 | 88.020 | 1.107× | 77.951 | 79.414 | 88.710 |
| `compiler` | pipe | 49.397 | 44.871 | 0.908× | 49.513 | 49.751 | 45.304 |
| `code` | null | 24.223 | 24.938 | 1.030× | 23.929 | 24.267 | 25.160 |
| `name` | null | 24.407 | 25.059 | 1.027× | 23.791 | 23.867 | 25.470 |
| `rare` | null | 24.272 | 25.074 | 1.033× | 23.863 | 24.278 | 25.319 |

## Replay

From the repository root, run `make -C examples/blood replay-apple`.
This checks the manifests, workload results and binary identities, then
prints the tables. For a new run using the trial as the default only
in a separate checkout, start with

```sh
trial=$(mktemp -d)
git worktree add --detach "$trial" 840c44c
cd "$trial"
export LEAN="$(elan which lean)"
make
make -C examples/blood HOST_CC=clang check
cd examples/blood
```

Continue with the [pinned source setup](../README.md#reproduction)
starting at `mkdir -p build/blood-sdk build/downloads`. Use
`HOST_CC=clang make compare-plain` and
`BBENCH=build/upstream/bbench sh bench.sh --with-main` for the
two stages. The [historical Linux figures](../README.md#historical-observations)
and [prior M4 results](../fused/README.md) are separate.
