#!/bin/sh
# Run from examples/blood. Every attempt has a new manifest and output.
set -eu
bin=${CLEAN:-../../build/clean}
cc=${HOST_CC:-cc}
mkdir -p build
root=$(mktemp -d build/short.XXXXXXXX)
echo "Evidence in $root"
case ${TARGET:-$(uname -m)} in
  arm64|aarch64|neon) flags="" ;;
  rosetta) flags="-arch x86_64 -mavx2 -mpopcnt" ;;
  x86_64|avx2) flags="-mavx2 -mpopcnt" ;;
  portable) flags="-Iportable -DTEST_PORTABLE"; echo "Using the portable test intrinsics" ;;
  *) echo "Unknown ISA" >&2; exit 2 ;;
esac
attempt() {
    name=$1
    d=$root/$name
    mkdir -p "$d/portable"
    cp Count.lean Short*.lean short.h short_neon.h short_scalar.h short/test.c ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean ../../toolchain/simd/bench.h "$d/"
    cp ../../toolchain/simd/portable/immintrin.h "$d/portable/"
    case $name in
      rewrite) cp short/movemask.h "$d/short.h"; cp short/movemask_neon.h "$d/short_neon.h" ;;
      sparse) cp short/sparse_neon.h "$d/short_neon.h" ;;
      base) ;;
      *) sed "$2" "$3" >"$d/${5:-$3}"; ! cmp -s "$d/${5:-$3}" "$3" || exit 1 ;;
    esac
    (
        cd "$d"
        sha256sum *.lean *.h *.c portable/*.h >inputs.sha256
        digest=$(sha256sum inputs.sha256)
        printf 'manifest %s inputs.sha256\n' "${digest%% *}" >run.clean
    )
    cat short.clean >>"$d/run.clean"
    if "$bin" verify "$d/run.clean" "$d/out" >"$d/log" 2>&1; then
        test "$#" -eq 1 && test -f "$d/out/verified" || { echo "accepted $name"; exit 1; }
    else
        # Both targets share the scalar suffix. In the fused scan the
        # same short_mask shift serves hits and LF. Match every error.
        expected=${4:-}
        if test "$name" = eof; then
            expected="$expected
$expected"
        elif test "$name" = armshift && grep -q 'short_mask(' "$d/short_neon.h"; then
            expected="$expected
high LF bit must map to lane 32"
        fi
        if test "$#" -eq 1 || test -e "$d/out/verified" || test -e "$d/out/.verified" ||
           test "$(sed -n 's/^.*error: //p' "$d/log")" != "$expected"; then
            cat "$d/log"; exit 1
        fi
        echo "Rejected $name: $expected"
        return
    fi
    (
        cd "$d/out/source"
        echo "Testing $name"
        "$cc" -std=c17 -O3 -Wall -Wextra -Werror $flags test.c -o ../../test
        ../../test
        "$cc" -std=c17 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
            -fno-sanitize-recover=all -fno-omit-frame-pointer $flags test.c -o ../../san
        ../../san
    )
}
attempt base
attempt shift 's/hi << 32/hi << 31/' short.h 'high hit bit must map to lane 32'
attempt carry 's/subborrow_u64(pending,/subborrow_u64(0,/' short.h 'incoming borrow must propagate'
attempt read 's/(p + j))/(p + j + 1))/' short.h 'shifted load exceeds the exact span'
attempt eof 's/return total + pending;/return total + 0;/' short_scalar.h 'unterminated matching line must count'
attempt extra 's/i += 64;/i += 64; total++;/' short.h 'unsupported SIMD syntax: header does not round-trip'
attempt armshift 's/hi << 32/hi << 31/' short_neon.h 'high hit bit must map to lane 32'
attempt armcarry 's/incoming = pending;/incoming = 0;/' short_neon.h 'incoming borrow must propagate'
attempt armread 's/x2(p + j);/x2(p + j + 1);/;s/x4(p + i + j);/x4(p + i + j + 1);/' short_neon.h 'shifted load exceeds the exact span'
attempt sparse
attempt pending 's/!pending/!0/' short/sparse_neon.h 'empty block cannot skip an incoming match' short_neon.h
attempt omitted 's/m.val\[3\]/m.val[2]/' short/sparse_neon.h 'empty test must cover all 64 lanes' short_neon.h
attempt row 's/vget_high_u8(pairs)/vget_low_u8(pairs)/' short/sparse_neon.h 'unsupported SIMD syntax: header does not round-trip' short_neon.h
attempt width 's/return short_scan(p, n, key, 4);/return short_scan(p, n, key, 3);/' short/sparse_neon.h 'unsupported SIMD syntax: header does not round-trip' short_neon.h
attempt rewrite
