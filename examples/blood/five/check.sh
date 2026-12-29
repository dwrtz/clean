#!/bin/sh
# From examples/blood. Public verification gets a fresh source ledger on every run.
set -eu
bin=${CLEAN:-../../build/clean}
cc=${HOST_CC:-cc}
mkdir -p build
root=$(mktemp -d build/five.XXXXXXXX)
echo "Five-byte evidence in $root"
attempt() {
    name=$1
    d=$root/$name
    mkdir "$d"
    cp Count.lean Short*.lean Five*.lean short.h short_neon.h short_scalar.h five/test.c \
        ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean ../../toolchain/simd/Probes.lean ../../toolchain/simd/bench.h "$d/"
    cp "$2" "$d/five_neon.h"
    if test "$#" -gt 2; then
        sed "$3" "$2" >"$d/five_neon.h"
        if cmp -s "$2" "$d/five_neon.h"; then echo "Missed mutation $name"; exit 1; fi
    fi
    (
        cd "$d"
        sha256sum *.lean *.h *.c >inputs.sha256
        digest=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${digest%% *}" >run.clean
    )
    cat five.clean >>"$d/run.clean"
    if "$bin" verify "$d/run.clean" "$d/out" >"$d/log" 2>&1; then
        test "$#" -eq 2 && test -f "$d/out/verified" || { echo "accepted $name"; exit 1; }
    else
        if test "$#" -eq 2 || test -e "$d/out/verified" || test -e "$d/out/.verified" ||
           test "$(sed -n 's/^.*error: //p' "$d/log")" != "${4:-}"; then
            cat "$d/log"; exit 1
        fi
        echo "Rejected $name: $4"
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
src=five/endpoints.h
attempt base five_neon.h
attempt endpoints "$src"
attempt start five/first.h
attempt pair five/pair.h
attempt short "$src" 's/n - i >= 68/n - i >= 67/' 'five-byte block needs 68 accessible bytes'
attempt key "$src" 's/key\[4\]/key[3]/' 'probe compares the wrong key byte'
attempt missing "$src" 's/i + 4);/i + 3);/;s/key\[4\]/key[3]/' 'probes must cover every key byte'
attempt overread "$src" 's/i + 4);/i + 5);/;s/key\[4\]/key[5]/' 'probe exceeds five-byte span
probes must cover every key byte'
attempt pending "$src" 's/!pending/!0/' 'early exit cannot skip an incoming match'
attempt lanes "$src" 's/m.val\[3\]/m.val[2]/' 'early exit must cover all 64 lanes'
attempt carry "$src" 's/incoming = pending;/incoming = 0;/' 'incoming borrow must propagate'
attempt tail "$src" 's/key, 5, i/key, 4, i/' 'unsupported five-byte syntax: header does not round-trip'
