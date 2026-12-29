#!/bin/sh
# A C mistake and an invalid proposal must each fail a specific proof.
set -eu
for kind in carry width fill; do
    work=$(mktemp -d build/reject.XXXXXXXX)
    cp build/audited/source/*.c build/audited/source/*.h build/audited/source/*.lean "$work/"
    case $kind in
        carry)
            sed 's/| carry/| (carry + carry)/' build/audited/source/tail.c >"$work/tail.c"
            failure="Tail.lean:.*error:"
            ;;
        fill)
            sed 's/set1_epi8(1), live/set1_epi8(0), live/' build/audited/source/lanes.h >"$work/lanes.h"
            failure="masked fill must be the neutral byte"
            ;;
        width)
            sed 's/CL_WIDTH 16/CL_WIDTH 128/' build/audited/source/v16u1.h >"$work/v16u1.h"
            failure="Profile.lean:.*error:"
            ;;
    esac
    (
        cd "$work"
        sha256sum * >inputs.sha256
        digest=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${digest%% *}" >project.clean
    )
    cat length.clean project.clean >>"$work/project.clean"
    if "${CLEAN:-../../build/clean}" verify "$work/project.clean" "$work/out" > "$work/log" 2>&1 ||
       test -f "$work/out/verified" || test -f "$work/out/.verified" ||
       ! grep -q "$failure" "$work/log"; then
        cat "$work/log" >&2
        echo "Missing expected $kind proof failure" >&2
        exit 1
    fi
    echo "Rejected $kind mutation before timing ($work/log)"
done
