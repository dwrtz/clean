#!/bin/sh
# Run from examples/blood after the root build. Preserve the source timestamp.
set -eu
export CLEAN=$(realpath "${CLEAN:-../../build/clean}")
mkdir -p build
scratch=$(mktemp -d build/stale.XXXXXXXX)
mkdir -p "$scratch/examples/blood" "$scratch/toolchain/simd"
cp ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean ../../toolchain/simd/Probes.lean "$scratch/toolchain/simd/"
cp ./*.h ./*.c ./*.lean ./*.clean Makefile verify.sh "$scratch/examples/blood/"
for dir in adaptive compact five; do
    mkdir "$scratch/examples/blood/$dir"
    cp "$dir"/*.h "$scratch/examples/blood/$dir/"
done
cd "$scratch/examples/blood"
reject_stale() {
    header=$1
    make verify >../initial.log 2>&1 || { cat ../initial.log; exit 1; }
    test -f build/verified/verified
    cp -p "$header" ../original.h
    sed "$2" ../original.h >"$header"
    touch -r ../original.h "$header"
    if make verify >../reject.log 2>&1 || test -L build/verified ||
       ! grep -Fq "$3" ../reject.log; then
        cat ../reject.log
        exit 1
    fi
    cp -p ../original.h "$header"
    echo "Stale verification removed after preserved-timestamp edit to $header ($scratch)"
}
reject_stale short_neon.h 's/hi << 32/hi << 31/' 'high hit bit must map to lane 32'
if test "$(uname -s)" = Darwin; then
    reject_stale compact/first_reverse.h 's/n - i >= 5/n - i >= 4/' \
        'tail must visit exactly the legal starts'
fi
