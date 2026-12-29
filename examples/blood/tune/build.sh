#!/bin/sh
# Build one finite recipe from the CLean snapshot, never a compiler command
# supplied by a result file. The instrumented binary sees only training data.
set -eu
tool=$1
recipe=$2
output=$3
cc=${HOST_CC:-gcc}
case "$tool" in
    cgrep) unit=g; threads=-pthread ;;
    cjq) unit=j; threads= ;;
    *) exit 2 ;;
esac
case "$tool-$recipe" in
    cgrep-[0123]-*|cjq-[0123]-*) export TUNE_SET=initial ;;
    cjq-[4567]-*) export TUNE_SET=latest ;;
    *) echo "Unknown plan $recipe" >&2; exit 2 ;;
esac
case "$recipe" in
    ?-o3|?-unroll|?-pgo|?-san) ;;
    *) echo "Unknown recipe $recipe" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "$PWD/build/compile.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
file=build/verified/source/$unit${recipe%%-*}.c
arch=-march=x86-64-v3
if test "$(uname -s)" = Darwin; then arch=-D_DARWIN_C_SOURCE; fi
compile() {
    "$cc" -std=c17 -O3 "$arch" -Wall -Wextra -Werror -Ibuild/verified \
        "$@" "$file" $threads -o "$tmp/tool"
}
case "$recipe" in
    *-o3) compile ;;
    *-unroll) compile -funroll-loops ;;
    *-san) compile -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer ;;
    *-pgo)
        compile "-fprofile-generate=$tmp"
        (cd build; ./tune-loop profile "$tool" screen "$tmp/tool")
        # Single-file training does not exercise the directory walker.
        # Optimize unvisited tree functions normally instead of for size.
        partial=
        if test "$tool" = cgrep; then partial=-fprofile-partial-training; fi
        compile "-fprofile-use=$tmp" $partial -Werror=missing-profile
        ;;
esac
mv "$tmp/tool" "$output"
