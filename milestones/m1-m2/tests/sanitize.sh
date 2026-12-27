#!/usr/bin/env bash
# Separate instrumented builds. Never use these objects for performance.
set -euo pipefail
cd "$(dirname "$0")"/..
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
for src in src original; do
  echo "Testing $src under address and undefined behavior sanitizers"
  for variant in scalar avx2; do
    "${CLANG:-clang-19}" --target=x86_64-unknown-linux-gnu -std=c17 -O1 -mavx2 -g \
        -fno-lto -ffreestanding -nostdlibinc -pedantic-errors -Werror \
        -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
        -c "$src/sad_$variant.c" -o "$scratch/$variant.o"
  done
  gcc -std=c17 -O1 -g -fno-lto -fno-omit-frame-pointer -fsanitize=address,undefined \
      -fno-sanitize-recover=all -no-pie tests/native.c "$scratch/scalar.o" "$scratch/avx2.o" \
      -o "$scratch/test"
  ASAN_OPTIONS=detect_leaks=0 "$scratch/test"
done
