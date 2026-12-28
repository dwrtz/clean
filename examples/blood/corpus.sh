#!/bin/sh
set -eu
cd build
if ! test -d corpus; then
    tmp=$(mktemp -d corpus.XXXXXXXX)
    (cd "$tmp" && ../generate)
    mv "$tmp" corpus
fi
cd corpus
sha256sum -c ../../corpus.sha256
find tree -type f | LC_ALL=C sort > ../tree.names
echo '5457079e17fd4337223bab4da202b6309663d9680e91a705afcc7aac8115fbe3  ../tree.names' | sha256sum -c -
xargs sha256sum < ../tree.names > ../tree.contents
echo 'e2c41164621f082496beb257f32aa3b66ff1cf9e30c73b9f3d47eb047b67f9c0  ../tree.contents' | sha256sum -c -
