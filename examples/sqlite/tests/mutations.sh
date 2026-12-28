#!/bin/sh
# A C mistake and an invalid proposal must each fail a specific proof.
set -eu
for kind in carry width; do
    work=$(mktemp -d build/reject.XXXXXXXX)
    cp build/audited/source/* "$work/"
    cp project.clean "$work/"
    case $kind in
        carry)
            sed -i 's/| carry/| (carry + carry)/' "$work/tail.c"
            failure="Tail.lean:.*error:"
            ;;
        width)
            sed -i 's/CL_WIDTH 16/CL_WIDTH 128/' "$work/v16u1.h"
            failure="Profile.lean:.*error:"
            ;;
    esac
    if "${CLEAN:-../../build/clean}" verify "$work/project.clean" "$work/out" > "$work/log" 2>&1 ||
       test -f "$work/out/verified" || ! grep -q "$failure" "$work/log"; then
        cat "$work/log" >&2
        echo "Missing expected $kind proof failure" >&2
        exit 1
    fi
    echo "Rejected $kind mutation before timing ($work/log)"
done
