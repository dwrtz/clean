#!/bin/sh
# From examples/blood, check the abstract scheduler through the public verifier.
set -eu
bin=${CLEAN:-../../build/clean}
src=lab/apple/workers
mkdir -p build
root=$(mktemp -d build/worker-model.XXXXXXXX)
echo "Work queue checks in $root"

attempt() {
    d=$root/$1
    mkdir "$d"
    sed "$2" "$src/WorkQueue.lean" >"$d/WorkQueue.lean"
    (
        cd "$d"
        sha256sum WorkQueue.lean >inputs.sha256
        hash=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${hash%% *}" >model.clean
    )
    cat "$src/model.clean" >>"$d/model.clean"
    if "$bin" verify "$d/model.clean" "$d/out" >"$d/log" 2>&1; then
        test "$1" = valid && test -f "$d/out/verified" || { echo "Accepted $1"; exit 1; }
        return
    fi
    if test "$1" = valid || test -e "$d/out/verified" || test -e "$d/out/.verified"; then
        cat "$d/log"
        exit 1
    fi
    # Require an actual proof failure in the expected theorem.
    lines=$(sed -n "/^theorem $3 /,/^$/{
        =
    }" "$d/WorkQueue.lean")
    for n in $lines; do
        if grep -q "WorkQueue.lean:$n:[0-9]*: error:" "$d/log"; then
            echo "Rejected $1 in $3"
            return
        fi
    done
    cat "$d/log"
    exit 1
}

attempt valid ''
attempt overfill 's/space : q.length < 64/space : q.length ≤ 64/' bounded
attempt drop 's/q ++ \[child\]/q/' account
attempt retire 's/s.ready = \[\] ∧ s.active = \[\]/s.ready = []/' quiescent
