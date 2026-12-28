# Validate and recompute medians from raw bbench wall times. Speedups shown
# here divide medians. The verdict uses bbench's separate paired estimator.
def median:
    sort | (length/2|floor) as $m |
    if length % 2 == 0 then (.[ $m-1 ] + .[$m]) / 2 else .[$m] end;
def two: . * 100 | round / 100;
def millis: . / 1000000 | two;
def checked:
    .config.runs as $runs |
    if (.config.verify and .config.locked and .config.shell == "none" and
        .config.order == "ABBA" and ($runs == 10 or $runs == 30) and .config.warmup == 3 and
        .parity.exit_code == 0 and .parity.parity_hash == "sha256" and
        (.results[1].command | contains(" --strict-fast ")) and
        (.results | length) == 3 and ([.results[].seq[]] | sort) == [range(3*$runs)] and
        all(.results[]; (.wall_ns|length)==$runs and all(.wall_ns[]; . > 0) and
            (((.wall_ns | median) - (.median_s * 1e9)) | fabs) < 0.01))
    then . else error("invalid receipt for " + .id) end;
checked |
[.results[].wall_ns | median] as $t |
[.id, ($t[0]|millis), ($t[1]|millis), ($t[2]|millis),
 ($t[0]/$t[1]|two), ($t[2]/$t[1]|two),
 (.results[1].speedup | keys[0])] | @tsv
