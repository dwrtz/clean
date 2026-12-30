#!/bin/sh
# Run from examples/blood. Only commands in the isolated toolchain PATH.
set -eu
src=lab/apple/handoff
mkdir -p build
root=$(mktemp -d build/handoff-check.XXXXXXXX)
echo "Handoff proof checks in $root"

test_unit() {
    d=$root/$1
    unit=$2
    mkdir "$d"
    cp "$src/$unit.lean" "$d/"
    if test "$unit" = Legacy; then
        original=$src/results/proofs/direct4/legacy.c
        file=legacy.c
    else
        original=$src/transfer.c
        file=transfer.c
        cp "$src/Ownership.lean" "$d/"
    fi
    sed "$3" "$original" >"$d/$file"
    if test "$4" != pass && cmp -s "$original" "$d/$file"; then exit 1; fi
    (
        cd "$d"
        sha256sum *.lean *.c >inputs.sha256
        hash=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${hash%% *}" >project.clean
    )
    grep "^pin .* $unit.lean$" "$src/units.clean" >>"$d/project.clean"
    if test "$unit" = Transfer; then cat "$src/owner.clean" >>"$d/project.clean"; fi
    grep "^unit $unit " "$src/units.clean" >>"$d/project.clean"
    if "${CLEAN:-../../build/clean}" verify "$d/project.clean" "$d/out" >"$d/log" 2>&1; then
        test "$4" = pass && test -f "$d/out/verified" || { echo "Accepted $1"; exit 1; }
        cmp "$d/out/$unit/input.c" "$d/out/source/$file"
        return
    fi
    if test "$4" != pass && test ! -e "$d/out/verified" && test ! -e "$d/out/.verified"; then
        lines=$(sed -n "/^theorem $4 /,/^$/{
            =
        }" "$d/out/$unit/$unit.lean")
        for line in $lines; do
            if grep -q "$unit.lean:$line:[0-9]*: error: omega" "$d/log"; then
                echo "Rejected $1 at $4"
                return
            fi
        done
    fi
    cat "$d/log"
    exit 1
}
test_unit original Legacy '' pass
test_unit threshold Legacy 's/7ULL/6ULL/;s/8ULL/7ULL/;s/9ULL/8ULL/' cl_legacy_spec
test_unit valid Transfer '' pass
test_unit retire Transfer 's/active - 1ULL/active - 2ULL/' cl_release_spec
test_unit lost Transfer 's/ready - taken/ready - 1ULL/' cl_left_spec
