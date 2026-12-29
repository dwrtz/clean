#!/bin/sh
# Run from examples/blood. Each edit gets new input hashes and its own audit.
set -eu
bin=${CLEAN:-../../build/clean}
cc=${HOST_CC:-cc}
mkdir -p build
root=$(mktemp -d build/adaptive.XXXXXXXX)
echo "Adaptive evidence in $root"
attempt() {
    name=$1
    d=$root/$name
    mkdir "$d"
    cp Count.lean Short*.lean Five*.lean Adaptive*.lean short.h short_neon.h short_scalar.h \
        five_neon.h five/first.h five/pair.h five/endpoints.h adaptive/router.h adaptive/test.c \
        ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean \
        ../../toolchain/simd/Probes.lean ../../toolchain/simd/bench.h "$d/"
    cp "adaptive/$2.h" "$d/adaptive.h"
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
    cat adaptive.clean >>"$d/run.clean"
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
attempt overread brief adaptive.h 's/n < 513/n < 512/' 'guard permits a shifted overread'
attempt partial brief adaptive.h 's/i < 512/i < 511/' 'sample requires whole blocks'
attempt key brief adaptive.h 's/key\[1\]/key[5]/' 'sample reads beyond key
sample compares the wrong key byte'
attempt wrong brief adaptive.h 's/key\[1\]/key[3]/' 'sample compares the wrong key byte'
attempt skipped brief adaptive.h 's/five_pair(p, n, key)/five_pair(p+64, n-64, key)/' \
    'adaptive dispatch must round-trip and pass the full span'
attempt limit brief adaptive.h 's/pairs >= 4/pairs >= 9223372036854775808/' \
    'threshold exceeds signed literal range'
attempt header brief router.h 's/count_five five_pair/count_five five_first/' 'unrecognized header binding'
# The direct control never calls the endpoints variant. Even dead callees must verify.
attempt dead adaptive endpoints.h 's/incoming = pending;/incoming = 0;/' 'invalid five-byte callee'
for variant in adaptive brief wide ends hybrid; do
    attempt "$variant" "$variant"
done
case $(uname -m) in
    arm64|aarch64) sh adaptive/routes.sh "$root" ;;
esac
