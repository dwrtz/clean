#!/bin/sh
# Run from examples/blood. Each edit gets new input hashes and its own audit.
set -eu
bin=${CLEAN:-../../build/clean}
cc=${HOST_CC:-cc}
suite=$1
mkdir -p build
root=$(mktemp -d build/$suite.XXXXXXXX)
echo "$suite evidence in $root"
attempt() {
    name=$1
    d=$root/$name
    mkdir "$d"
    cp Count.lean Short*.lean Five*.lean Adaptive*.lean short.h short_neon.h short_scalar.h \
        five_neon.h five/first.h five/pair.h five/endpoints.h adaptive/router.h adaptive/test.c \
        ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean \
        ../../toolchain/simd/Probes.lean ../../toolchain/simd/bench.h "$d/"
    if test "$suite" = compact || test "$suite" = layout; then cp Compact*.lean "$d/"; fi
    if test "$suite" = layout; then
        cp layout/Packed*.lean layout/test.c "$d/"
        cp compact/first_reverse.h "$d/adaptive.h"
        cp "layout/$2.h" "$d/packed.h"
    elif test "$2" = adaptive; then
        cp adaptive/adaptive.h "$d/adaptive.h"
    else
        cp "$suite/$2.h" "$d/adaptive.h"
    fi
    if test "$#" -gt 2; then
        sed "$4" "$d/$3" >"$d/edit"
        if cmp -s "$d/$3" "$d/edit"; then echo "Missed mutation $name"; exit 1; fi
        mv "$d/edit" "$d/$3"
    fi
    (
        cd "$d"
        sha256sum *.lean *.h *.c >inputs.sha256
        hash=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${hash%% *}" >run.clean
    )
    cat "$suite.clean" >>"$d/run.clean"
    if "$bin" verify "$d/run.clean" "$d/out" >"$d/log" 2>&1; then
        test "$#" -eq 2 && test -f "$d/out/verified" || { echo "accepted $name"; exit 1; }
    else
        if test "$#" -eq 2 || test -e "$d/out/verified" || test -e "$d/out/.verified" ||
           test "$(sed -n 's/^.*error: //p' "$d/log")" != "${5:-}"; then
            cat "$d/log"; exit 1
        fi
        echo "Rejected $name: $5"
        return
    fi
    case $(uname -m) in
        arm64|aarch64) ;;
        *) echo "Verified $name. Native NEON execution requires arm64."; return ;;
    esac
    (
        cd "$d/out/source"
        echo "Testing $name"
        "$cc" -std=c17 -O3 -Wall -Wextra -Werror test.c -o ../../test
        ../../test
        "$cc" -std=c17 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
            -fno-sanitize-recover=all -fno-omit-frame-pointer test.c -o ../../san
        ../../san
    )
}
