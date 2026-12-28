#!/bin/sh
set -eu
mkdir -p build/downloads build/independent
archive=build/downloads/Packages.xz
if ! test -f "$archive"; then
    url=https://snapshot.debian.org/archive/debian/20261125T000000Z/dists/trixie/main/binary-amd64/Packages.xz
    curl -fLsS --retry 3 -o "$archive.part" "$url"
    mv "$archive.part" "$archive"
fi
echo "be3d7d96a040eda0505c1808cccc67f183bbc05dff0842c50f88e6c396557412  $archive" | sha256sum -c -
cd build/independent
xz -dc ../downloads/Packages.xz > Packages
../inputs
sha256sum -c ../../lab/inputs.sha256
