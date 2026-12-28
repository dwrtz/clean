#!/bin/sh
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cd build
d=$(mktemp -d groups.XXXXXXXX)
sha256sum cgrep upstream/bgrep bin/rg groups >"$d/tools.sha256"
./groups >"$d/groups.csv"
sha256sum --quiet -c "$d/tools.sha256"
awk -f ../lab/groups.awk "$d/groups.csv"
ln -s "$d" "$d/current"
mv -Tf "$d/current" grouped
