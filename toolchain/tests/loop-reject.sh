#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/base.h" <<'C'
#include <stdint.h>

/*@ count n 1024; span data 2 2; */
static inline void cl_compact(uint32_t *restrict data, unsigned n) {
    for (unsigned j = 0; j < n; ++j) {
        data[j] = data[j * 2u + 1u];
    }
}

/*@ count n 3; stride step 64; span out step 1; span aux 1 1; */
static inline void cl_clear(unsigned char *restrict out, unsigned char *restrict aux,
                            unsigned n, unsigned step) {
    for (unsigned i = 0; i < n; ++i) {
        out[i * step] = 0;
        aux[i] = 0;
    }
}
C

fail() {
    echo "Loop rejection test failed at $name: $1" >&2
    cat "$tmp/log" >&2
    exit 1
}
reject_edit() {
    name=$1
    out="$tmp/$name"
    sed "$2" "$tmp/base.h" > "$tmp/input.h"
    : > "$tmp/log"
    if cmp -s "$tmp/base.h" "$tmp/input.h"; then fail 'missing edit site'; fi
    status=0
    ./build/clean build "$tmp/input.h" examples/Buffers.lean "$out" > "$tmp/log" 2>&1 || status=$?
    test "$status" -eq 1 || fail "exit status $status"
    grep -Fq "$diagnostic" "$tmp/log" || fail "missing $diagnostic"
    for file in checked.h input.o checked.o clean; do
        test ! -e "$out/$file" || fail "published $file"
    done
}

# Reject noncanonical or unsupported C before any generated data reaches Lean.
diagnostic='loop C byte'
reject_edit directive 's/static inline void cl_clear/#define clear/'
reject_edit comment 's|data\[j\] =|data[j] /* extra */ =|'
reject_edit fused-keyword 's/static inline/staticinline/'
reject_edit invalid-name 's/cl_compact/cl_"compact/'
reject_edit reserved 's/data/while/g'
reject_edit overlong 's/data/abcdefghijklmnopabcdefghijklmnopabcdefghijklmnopabcdefghijklmnop/g'
reject_edit duplicate 's/aux/out/g'
reject_edit shadow 's/j/n/g'
reject_edit wrong-order 's/restrict out/restrict aux/'
reject_edit missing-restrict 's/restrict data/data/'
reject_edit mixed-elements 's/unsigned char \*restrict aux/float *restrict aux/'
reject_edit missing-stride 's/, unsigned step)/)/'
reject_edit stale-stride 's/stride step 64; //'
reject_edit missing-span 's/span data 2 2; //'
reject_edit octal 's/n 1024/n 01024/'
reject_edit oversized 's/n 1024/n 4294967296/'
reject_edit zero-factor 's/data 2 2/data 0 2/'
reject_edit nonzero-start 's/j = 0/j = 1/'
reject_edit inclusive 's/j < n/j <= n/'
reject_edit wrong-update 's/++i/++step/'
reject_edit unknown 's/= data\[/= other[/'
reject_edit wrong-index 's/= data\[j/= data[n/'
reject_edit signed 's/2u/2/'
reject_edit detached-suffix 's/2u/2 u/'
reject_edit unit-factor 's/2u/1u/'
reject_edit zero-lane 's/+ 1u/+ 0u/'
reject_edit huge-lane 's/+ 1u/+ 4294967296u/'
reject_edit side-effect 's/data\[j\]/data[j++]/'
reject_edit empty-body '/data\[j\] =/d'
reject_edit truncated '$d'
echo 'Rejected malformed buffer loops'

# Each change parses and must fail the safety proof before user contracts.
diagnostic='safe = true'
reject_edit lane-out-of-bounds 's/+ 1u/+ 2u/'
# The last subscript for n = 3 wraps to zero in unsigned arithmetic.
reject_edit stride-overflow 's/step 64/step 2147483648/'
reject_edit const-store 's/uint32_t/const uint32_t/'
reject_edit duplicate-store '/data\[j\] =/p'
reject_edit read-after-store 's/aux\[i\] = 0/aux[i] = out[i * step]/'
echo 'Lean rejected unsafe buffer loops'
