# Direct search with the single-lane short counter on Apple M4

The [verified challenger](../../../layout/README.md) reduced
`lib_count` from 6.800 to 6.427 ms, winning 14 of 16 pairs. This
is 1.842× relative to source-built Blood. It is the only task in
the original process suite that invokes the changed kernel.
The independent CLI confirmation voted **KEEP**. This public
benchmark had no vote.

The control was the Apple production build at `be28ad2`, identical
to the [previous winner](../compact/README.md). The
[host record](plain/host.txt) matches the verified
[binary freeze](../../../layout/results/apple/cli-freeze.json).
Fetched main at `ce0be1b` includes the Linux/x86 changes. That
revision was not executed on this arm64 machine. The earlier
[Apple port of main](../README.md) is a historical comparison.

The Apple M4 host was unpinned with 88.49% and 84.97% idle in
the two preceding samples. The runs used strict mode, parity
checks, fresh processes, source-built bgrep 0.1.9 and bjq 0.1.2,
the original worker limits and destinations. Each query reads the
live file or tree. No indexing, saved file lists, preprocessing,
persistent application caches or grouped searches were used.
OS pages may be warm.

## Process harness

**2/20 at 2×**, geometric mean **1.435×**. The [raw times](plain/samples.csv)
include 16 balanced rounds after two warmups with drained pipes.
Only `dependencies` and `dense_count` reached the target.
Ratios divide medians before rounding.

| Process workload | Production ms | Trial ms | Blood ms | Blood / trial |
| --- | ---: | ---: | ---: | ---: |
| `dependencies` | 10.202 | 10.249 | 21.185 | 2.067× |
| `dev_names` | 10.424 | 10.430 | 8.983 | 0.861× |
| `arch_count` | 10.581 | 10.496 | 9.232 | 0.880× |
| `lib_count` | 6.800 | 6.427 | 11.841 | 1.842× |
| `edge_lines` | 14.843 | 14.832 | 22.328 | 1.505× |
| `dense_count` | 15.085 | 15.173 | 72.840 | 4.801× |
| `error_count` | 4.641 | 4.559 | 5.970 | 1.310× |
| `big_packages` | 7.995 | 8.118 | 9.768 | 1.203× |
| `package_fields` | 9.093 | 8.992 | 12.686 | 1.411× |
| `sections` | 8.364 | 8.335 | 10.768 | 1.292× |
| `slow_nodes` | 9.714 | 9.844 | 11.882 | 1.207× |
| `sensor_fields` | 11.012 | 10.960 | 14.427 | 1.316× |
| `log_regex` | 12.885 | 12.868 | 14.849 | 1.154× |
| `array_filter` | 9.036 | 9.137 | 16.530 | 1.809× |
| `log_count` | 11.615 | 11.645 | 15.010 | 1.289× |
| `json_levels` | 9.186 | 9.264 | 17.542 | 1.894× |
| `json_select` | 9.305 | 9.459 | 18.682 | 1.975× |
| `tiny_files` | 87.948 | 87.853 | 102.825 | 1.170× |
| `compiler` | 26.862 | 26.834 | 29.013 | 1.081× |
| `rare` | 25.903 | 26.160 | 29.635 | 1.133× |

## bbench

**1/12 at 2×**, geometric mean **1.271×**. These tasks overlap the
process suite. The [original three-program runs](plain/bbench/samples.jsonl)
used three warmups and ten measurements per program with ABBA order.
The additional [four-program control](with-main/samples.jsonl)
includes the production CLI and has no effect on the score.
The only pass was `jq_select`. Both cjq executables were identical,
so this threshold crossing cannot be credited to the cgrep rewrite.

| bbench task | Sink | Trial ms | Blood ms | Blood / trial | Control production ms | Control trial ms | Control Blood ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grep_regex` | pipe | 12.164 | 14.181 | 1.166× | 12.728 | 12.523 | 14.835 |
| `jq_array` | pipe | 9.011 | 16.363 | 1.816× | 9.012 | 8.992 | 16.199 |
| `jq_levels` | pipe | 9.152 | 17.311 | 1.892× | 8.921 | 8.980 | 17.130 |
| `jq_select` | pipe | 9.015 | 18.235 | 2.023× | 8.830 | 8.998 | 18.114 |
| `regex_count` | null | 11.249 | 14.853 | 1.320× | 12.220 | 12.231 | 15.900 |
| `error_latency` | null | 9.400 | 9.491 | 1.010× | 9.745 | 9.843 | 9.812 |
| `literal` | pipe | 5.599 | 6.929 | 1.238× | 5.680 | 5.732 | 7.146 |
| `tree` | null | 86.065 | 100.434 | 1.167× | 85.688 | 86.729 | 96.038 |
| `compiler` | pipe | 49.405 | 45.783 | 0.927× | 51.962 | 51.728 | 48.588 |
| `code` | null | 26.418 | 28.622 | 1.083× | 26.435 | 26.663 | 28.139 |
| `name` | null | 25.906 | 27.399 | 1.058× | 26.315 | 27.851 | 28.476 |
| `rare` | null | 26.686 | 28.585 | 1.071× | 26.320 | 27.167 | 28.317 |

## Reproduction

From the repository root, `make -C examples/blood replay-layout`
checks the hashes, votes, commands and samples and prints both
tables. To time the archived pair again on the recorded toolchain,
build the [source rivals](../README.md#reproduction) and run

```sh
set -eu
export LEAN="$(elan which lean)" HOST_CC=clang CC=clang
make
make -C examples/blood target-tools
log=$(mktemp)
python3 examples/blood/layout/reproduce.py >"$log"
pair=$(head -1 "$log")
cd examples/blood
sh adaptive/blood.sh "$pair/after/examples/blood/build/cgrep" \
    "$pair/before/examples/blood/build/cgrep"
```

To repeat the placement comparison separately with those same
executables, use the independent Packages input from the build above.

```sh
python3 layout/diagnose.py --home "$pair/before/examples/blood" \
    --before "$pair/controls/previous" >"$log"
python3 layout/original.py "$(head -1 "$log")" "$pair/controls/previous"
```

The last command expects the installed `build/cgrep` to be the
recorded production CLI. It checks the hash before timing.
