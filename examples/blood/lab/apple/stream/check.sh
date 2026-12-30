#!/bin/sh
# From examples/blood. Mutate the C only, keeping the pinned theorem statements.
set -eu
src=lab/apple/stream
mkdir -p build
root=$(mktemp -d build/batch-proof.XXXXXXXX)
echo "Queue arithmetic checks in $root"
attempt() {
    d=$root/$1
    mkdir "$d"
    cp "$src/Slots.lean" "$d/"
    sed "$2" "$src/slots.c" >"$d/slots.c"
    (
        cd "$d"
        sha256sum Slots.lean slots.c >inputs.sha256
        hash=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${hash%% *}" >project.clean
    )
    cat "$src/slots.clean" >>"$d/project.clean"
    if "${CLEAN:-../../build/clean}" verify "$d/project.clean" "$d/out" >"$d/log" 2>&1; then
        test "$1" = valid && test -f "$d/out/verified" || { echo "Accepted $1"; exit 1; }
        cmp "$d/out/Slots/input.c" "$d/out/source/slots.c"
        return
    fi
    if test "$1" = valid || test -e "$d/out/verified" || test -e "$d/out/.verified"; then
        cat "$d/log"
        exit 1
    fi
    file=$d/out/Slots/Slots.lean
    lines=$(sed -n "/^theorem $3 /,/^$/{
        =
    }" "$file")
    for n in $lines; do
        if grep -q "Slots.lean:$n:[0-9]*: error: omega" "$d/log"; then
            echo "Rejected $1 at $3"
            return
        fi
    done
    cat "$d/log"
    exit 1
}
attempt valid ''
attempt overfill 's/batch <= 64ULL - used/batch <= 65ULL - used/' cl_room_spec
attempt wrap 's/offset - 64ULL/offset - 63ULL/' cl_slot_spec
