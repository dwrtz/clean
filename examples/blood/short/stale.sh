#!/bin/sh
# Run from examples/blood after the root build. Preserve the source timestamp.
set -eu
export CLEAN=$(realpath "${CLEAN:-../../build/clean}")
mkdir -p build
scratch=$(mktemp -d build/stale.XXXXXXXX)
mkdir -p "$scratch/examples/blood" "$scratch/toolchain/simd"
cp ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean ../../toolchain/simd/Probes.lean "$scratch/toolchain/simd/"
cp ./*.h ./*.c ./*.lean ./*.clean Makefile verify.sh "$scratch/examples/blood/"
cd "$scratch/examples/blood"
make verify >../initial.log 2>&1 || { cat ../initial.log; exit 1; }
test -f build/verified/verified
touch -r short_neon.h ../timestamp
sed 's/hi << 32/hi << 31/' short_neon.h >../wrong.h
cp ../wrong.h short_neon.h
touch -r ../timestamp short_neon.h
if make verify >../reject.log 2>&1 || test -L build/verified ||
   ! grep -Fq 'high hit bit must map to lane 32' ../reject.log; then
    cat ../reject.log
    exit 1
fi
echo "Stale verification removed after preserved-timestamp edit ($scratch)"
