# Shared by the timing driver and the untimed predicate tracer.
regex='svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}'
workload grep_regex grep pipe single -j1 "$regex" log50m.txt
workload jq_array jq pipe single -r '.[] | select(.status >= 500) | .id' array15m.json
if test "$variant" != confirm; then
    workload jq_levels jq pipe single -r '.level' events.ndjson
    workload jq_select jq pipe single -c 'select(.status >= 400) | {id, level, ms}' events.ndjson
    workload regex_count grep null single -j1 -c "$regex" log50m.txt
    workload error_latency grep null single -j1 -c 'ERROR.*ms=[89][0-9]{2}' log50m.txt
    workload literal grep pipe single -j1 -c ERROR log50m.txt
    workload tree grep null tree -c NEEDLE_A tree
    if test "${1-}" = --source || test "$variant" = indexed || test "$variant" = with-main; then
        workload compiler grep pipe source -j1 -n 'pub fn' compiler
        workload code grep null tree -n 'pub fn' compiler
        workload name grep null tree -n Lineage compiler
        workload rare grep null tree -n VM_MAX_BYTES compiler
    fi
fi
