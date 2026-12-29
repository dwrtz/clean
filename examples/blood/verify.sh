#!/bin/sh
# Stage one snapshot for verification and all native builds.
set -eu
matches_source() {
    for path do
        case "$path" in
            compact/*.h) cmp -s "$path" build/verified/source/adaptive.h || return 1 ;;
            *.lean|*.c|*.h) cmp -s "$path" "build/verified/source/${path##*/}" || return 1 ;;
        esac
    done
}
if test "${1-}" = --if-current; then
    shift
    if test -f build/verified/verified && test -f build/verified/checkout.sha256 &&
       sha256sum "$@" | cmp -s - build/verified/checkout.sha256 && matches_source "$@" &&
       (cd build/verified/source && sha256sum -c --quiet inputs.sha256); then
        exit 0
    fi
fi
if test -L build/verified; then unlink build/verified; fi
dir=$(mktemp -d build/verify.XXXXXXXX)
if test "$#" -gt 0; then sha256sum "$@" >"$dir/checkout.sha256"; fi
counter=short.clean
for path do
    if test "$path" = five.clean; then
        # Removing the trial's additions must recover the reviewed recipe.
        sed -e '/^pin .* Five.*\.lean$/d' -e '/^pin .* Probes\.lean$/d' \
            -e '/^module Probes\.lean$/,/^module ShortProof\.lean$/{ /^module ShortProof\.lean$/!d; }' \
            -e '/^append Five/d' -e '/^require CLean\.Five /d' -e '/^oblige CLean\.Five\./d' \
            five.clean | cmp - short.clean
        cp ../../toolchain/simd/Probes.lean five_neon.h "$dir/"
        counter=five.clean
    elif test "$path" = adaptive.clean || test "$path" = compact.clean; then
        test "$counter" = five.clean
        # Preserve the original short and five-byte obligations verbatim.
        sed -e '/^pin .* AdaptiveSource\.lean$/d' -e '/^pin .* CompactSource\.lean$/d' \
            -e '/^module AdaptiveSource\.lean$/,/^module ShortProof\.lean$/{ /^module ShortProof\.lean$/!d; }' \
            -e '/^append Adaptive/d' -e '/^append Compact/d' \
            -e '/^oblige CLean\.Adaptive\./d' -e '/^require CLean\.Compact /d' \
            -e '/^oblige CLean\.Compact\./d' "$path" | cmp - five.clean
        cp five/first.h five/pair.h five/endpoints.h adaptive/router.h "$dir/"
        counter=$path
    elif test "$path" = layout.clean; then
        test "$counter" = compact.clean
        sed -e '/^pin .* PackedSource\.lean$/d' \
            -e '/^module PackedSource\.lean$/,/^module ShortProof\.lean$/{ /^module ShortProof\.lean$/!d; }' \
            -e '/^append Packed/d' -e '/^require CLean\.Packed /d' \
            -e '/^oblige CLean\.Packed\./d' layout.clean | cmp - compact.clean
        cp layout/Packed*.lean layout/packed.h "$dir/"
        counter=layout.clean
    elif test "$path" = adaptive/adaptive.h || test "$path" = compact/first_reverse.h; then
        cp "$path" "$dir/adaptive.h"
    fi
done
cp *.lean ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean short.h short_neon.h bytevec.h short_scalar.h query.c search.c policy.c cgrep.c cjq.c tree.h index.h "$dir/"
(
    cd "$dir"
    for n in 0 1 2 3; do
        printf '#define CGREP_PLAN %s\n#include "cgrep.c"\n' "$n" >"g$n.c"
    done
    for n in 0 1 2 3 4 5 6 7; do
        printf '#define CJQ_PLAN %s\n#include "cjq.c"\n' "$n" >"j$n.c"
    done
    sha256sum *.lean *.c *.h >inputs.sha256
    digest=$(sha256sum inputs.sha256)
    printf 'manifest %s inputs.sha256\n' "${digest%% *}" >run.clean
)
cat "$counter" project.clean >> "$dir/run.clean"
"${CLEAN:-../../build/clean}" verify "$dir/run.clean" "$dir/out"
test -f "$dir/out/verified"
cmp "$dir/out/Search/input.c" "$dir/out/source/search.c"
cmp "$dir/out/Query/input.c" "$dir/out/source/query.c"
cmp "$dir/out/Policy/input.c" "$dir/out/source/policy.c"
if test "$#" -gt 0; then
    sha256sum -c --quiet "$dir/checkout.sha256"
    cp "$dir/checkout.sha256" "$dir/out/"
fi
ln -sfn "${dir#build/}/out" build/verified
