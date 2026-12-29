#!/bin/sh
# Stage one snapshot for verification and all native builds.
set -eu
matches_source() {
    for path do
        case "$path" in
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
# The extended recipe checks both domains in one Lean invocation per module.
# Removing its additions must recover the original reviewed recipe exactly.
sed -e '/^pin .* Five.*\.lean$/d' -e '/^pin .* Probes\.lean$/d' \
    -e '/^module Probes\.lean$/,/^module ShortProof\.lean$/{ /^module ShortProof\.lean$/!d; }' \
    -e '/^append Five/d' -e '/^require CLean\.Five /d' -e '/^oblige CLean\.Five\./d' \
    five.clean | cmp - short.clean
cp *.lean ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean ../../toolchain/simd/Probes.lean \
    short.h short_neon.h five_neon.h bytevec.h short_scalar.h query.c search.c policy.c cgrep.c cjq.c tree.h index.h "$dir/"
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
cat five.clean project.clean >> "$dir/run.clean"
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
