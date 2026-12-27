#!/bin/sh
# Keep FTLC source archives separate from the normal backend's objects.
set -eu
compiler=$(command -v "$FTLC") || { echo "Set FTLC to the compiler path" >&2; exit 1; }
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
ln -s "$(realpath "$compiler")" "$t/ftlc"
export CC="$t/ftlc"
"$CC" --version
cp -R Makefile lean-toolchain toolchain examples "$t/"
mkdir "$t/audio"
cp -R audio/Makefile audio/src audio/tests audio/include audio/tools audio/bench "$t/audio/"
make -C "$t" CC="$CC" bootstrap
"$t/build/clean" build examples/min.c examples/Min.lean "$t/min"
"$t/build/clean" build examples/buffers.h examples/Buffers.lean "$t/buffers" examples/buffers_main.c
"$t/buffers/clean"

# A change in the selected lane must survive optimization in the listing.
sed 's/ + 1u//' examples/buffers.h | "$CC" -std=c17 -O2 -g0 -Wall -Wextra -Werror \
    -x c -S - -o "$t/wrong.s" -Dstatic= -Dinline=
grep -q '^cl_compact:$' "$t/wrong.s"
if cmp -s "$t/wrong.s" "$t/buffers/input.s"; then
    echo "FTLC comparison missed a changed lane" >&2
    exit 1
fi

# Compare complete linked programs with each verified transfer header.
"$t/build/clean" audio "$t/proofs"
make -C "$t/audio" CC="$CC" build/test build/test_async build/transfers-test build/quality
"$t/audio/build/test"
"$t/audio/build/test_async"
"$t/audio/build/transfers-test"
"$t/audio/build/quality" fixed
"$t/audio/build/quality" async
cp "$t/proofs/transfers/checked.h" "$t/audio/src/transfers.h"
mv "$t/audio/build/test_async" "$t/before"
make -C "$t/audio" CC="$CC" build/test_async
cmp "$t/before" "$t/audio/build/test_async"
echo 'FTLC bootstrap, scalar, buffer and static audio checks passed'
