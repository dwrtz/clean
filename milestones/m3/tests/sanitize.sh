#!/usr/bin/env bash
# Independent instrumentation builds. Timings always use the uninstrumented objects.
set -euo pipefail
cd "$(dirname "$0")"/..
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
san=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}"
for mode in src bulk; do
    printf 'AddressSanitizer + UndefinedBehaviorSanitizer, %s/vec.c, %s\n' "$mode" "$ASAN_OPTIONS"
    "${CLANG:-clang-19}" --target=x86_64-unknown-linux-gnu -std=c17 -O1 -g -fno-lto \
        -ffreestanding -nostdlibinc -pedantic-errors -Werror -Isrc "${san[@]}" \
        -c "$mode/vec.c" -o "$tmp/vector.o"
    for name in native libc; do
        extra=()
        if [[ $name = libc ]]; then extra=(src/allocator.c); fi
        gcc -std=c17 -O1 -g -Isrc -no-pie -fno-lto "${san[@]}" tests/"$name".c \
            "$tmp/vector.o" "${extra[@]}" -o "$tmp/test"
        "$tmp/test"
    done
done
