#!/bin/sh
# The Linux x86-64 release comparison uses immutable downloaded artifacts.
set -eu
mkdir -p build/downloads build/bin build/lib
if test "$(uname -sm)" = "Darwin arm64"; then
    # Native source comparison only. Both reference hashes go in the receipt.
    for ref in rg jq; do
        path=$(command -v "$ref")
        ln -sfn "$path" "build/bin/$ref"
    done
    exit 0
fi
cd build/downloads

fetch() {
    if ! test -f "$1"; then
        curl -fLsS --retry 3 -o "$1.part" "$3"
        mv "$1.part" "$1"
    fi
    printf '%s  %s\n' "$2" "$1" | sha256sum -c -
}

blood() {
    archive="$1-$2-linux-x64.tar.gz"
    fetch "$archive" "$3" "https://anoma.ly/release/$1/files/$3/$archive"
    tar xzf "$archive" -C ../bin "$1"
}

blood bgrep 0.1.9 329abdc0d96467cb97d56cbfdc4f8c64dff051c97ae284deccbf1e81ac6d37fb
blood bjq 0.1.2 8757312032b4f1be78102a0773683cab7369937d70bacd451622c1c1d7fa939e

archive=https://archive.ubuntu.com/ubuntu/pool
snapshot=https://snapshot.ubuntu.com/ubuntu/20261115T030000Z/pool/main/j/jq
fetch rg.deb c5ae63c7bee915b1cfc9f0bd07c55b4ce7f2bcd1133cba4da56719aac26101a4 \
    "$archive/universe/r/rust-ripgrep/ripgrep_14.1.0-1_amd64.deb"
fetch jq.deb f59183392f84fe67b407b494d8ba6185e9b0e4a106ffcb369490bd20a83fd40e \
    "$snapshot/jq_1.7.1-3ubuntu0.24.04.2_amd64.deb"
fetch libjq.deb 078fbf38b2e7c3f24cc5dc894d1bb03b617894b887a6e13d5943e13818e724f3 \
    "$snapshot/libjq1_1.7.1-3ubuntu0.24.04.2_amd64.deb"
fetch libonig.deb 605f42287d2bcb6c84f5a02377c7cd777090c5e857259a4030a571989f19dde2 \
    "$archive/main/libo/libonig/libonig5_6.9.9-1build1_amd64.deb"
for name in rg jq libjq libonig; do dpkg-deb -x "$name.deb" ubuntu; done
cp ubuntu/usr/bin/rg ubuntu/usr/bin/jq ../bin/
cp -a ubuntu/usr/lib/x86_64-linux-gnu/libjq.so.* ubuntu/usr/lib/x86_64-linux-gnu/libonig.so.* ../lib/
cd ../bin
sha256sum -c ../../rivals.sha256
