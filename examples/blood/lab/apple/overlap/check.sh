#!/bin/sh
# From examples/blood. The contract pin stays fixed across all mutations.
set -eu
src=lab/apple/overlap
mkdir -p build
root=$(mktemp -d build/claim-check.XXXXXXXX)
echo "Claim proof checks in $root"
test_claim() {
    d=$root/$1
    mkdir "$d"
    cp "$src/Claim.lean" "$d/"
    sed "$2" "$src/claim.c" >"$d/claim.c"
    if test "$1" != valid && cmp -s "$src/claim.c" "$d/claim.c"; then exit 1; fi
    (
        cd "$d"
        sha256sum Claim.lean claim.c >inputs.sha256
        hash=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${hash%% *}" >project.clean
    )
    cat "$src/claim.clean" >>"$d/project.clean"
    if "${CLEAN:-../../build/clean}" verify "$d/project.clean" "$d/out" >"$d/log" 2>&1; then
        test "$1" = valid && test -f "$d/out/verified" || { echo "Accepted $1"; exit 1; }
        cmp "$d/out/Claim/input.c" "$d/out/source/claim.c"
        return
    fi
    if test "$1" != valid && test ! -e "$d/out/verified" && test ! -e "$d/out/.verified"; then
        lines=$(sed -n "/^theorem $3 /,/^$/{
            =
        }" "$d/out/Claim/Claim.lean")
        for line in $lines; do
            if grep -q "Claim.lean:$line:[0-9]*: error: omega" "$d/log"; then
                echo "Rejected $1 at $3"
                return
            fi
        done
    fi
    cat "$d/log"
    exit 1
}
test_claim valid ''
test_claim extra 's/> 4ULL ? 4ULL/> 4ULL ? 5ULL/' cl_lanes_spec
test_claim empty 's/ready == 0ULL ? 0ULL/ready == 0ULL ? 1ULL/' cl_claim_spec
test_claim reserve 's/3ULL - active/2ULL - active/' cl_claim_spec
test_claim busy 's/active < 4ULL/active <= 4ULL/' cl_claim_spec
