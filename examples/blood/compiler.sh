#!/bin/sh
# Optional secondary workload. The public source is newer than the 0.0.17 tree.
set -eu
id=be7b171416f1bac87becd98a04b8500d7f0d89c7
mkdir -p build/downloads
archive="build/downloads/$id.tar.gz"
if ! test -f "$archive"; then
    curl -fLsS --retry 3 -o "$archive.part" "https://codeload.github.com/anomalyco/blood/tar.gz/$id"
    mv "$archive.part" "$archive"
fi
printf '%s  %s\n' 47e83b9ed46334a719cf670b719a0ae7e1a509d8cfd571f0a683ba20ec00721a "$archive" | sha256sum -c -
if test "${1-}" = --build; then
    compiler=$(command -v "${BLOOD:-blood}") || {
        echo 'Install Blood and set BLOOD to its path (see README.md).' >&2
        exit 2
    }
    compiler=$(realpath "$compiler")
    src=$(mktemp -d build/blood.XXXXXXXX)
    trap 'rm -rf "$src"' EXIT
    tar xzf "$archive" --strip-components=1 -C "$src"
    if test "$(uname -sm)" = "Darwin arm64"; then
        # Use the toolchain's native Apple Silicon target.
        unset BLOOD_CPU
        cache=$(mktemp -d)
        trap 'rm -rf "$src" "$cache"' EXIT
        export BLOOD_CACHE_DIR="$cache"
    else
        export BLOOD_CPU=x86-64-v3
    fi
    mkdir -p build/upstream
    for tool in bbench bgrep bjq; do
        (cd "$src"; "$compiler" build "$tool.main" --release -o "../upstream/$tool")
        "build/upstream/$tool" --version
    done
    exit 0
fi

tar xzf "$archive" --strip-components=1 -C build/corpus "blood-$id/compiler"
cd build/corpus
find compiler -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > ../compiler.files
echo 'eeedc63807efecbd0bf38243de449cbe9b61ce2f69b3bf5fd94861d574e541cc  ../compiler.files' | sha256sum -c -
