#!/bin/sh
# Keep the Apple ledger stable. Stage the Linux files by their include names.
# The public verifier checks the same scalar, AVX2 and NEON contract first.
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
counter=short.clean
cp *.lean linux/*Extra.lean ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean \
    short.h short_neon.h bytevec.h short_scalar.h query.c search.c policy.c cjq.c \
    linux/cgrep.c linux/tree.h linux/index.h "$dir/"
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
cat "$counter" project.clean linux/extra.clean >> "$dir/run.clean"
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
