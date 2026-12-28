#!/bin/sh
# Supplement the normal direct comparison with a mixed corpus root.
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
previous=$(realpath "${COMPARE_BEFORE:-build/before}/cgrep")
cd build
dir=$(mktemp -d walk.XXXXXXXX)
check() {
    awk '$2=="before/cgrep" { print $1 "  previous"; next }
         $2=="cgrep" || $2=="measure" || $2=="bin/rg" || $2=="upstream/bgrep" { print }' \
        plain/host.txt >"$dir/tools.sha256"
    test "$(wc -l <"$dir/tools.sha256")" = 5
    (cd "$dir"; sha256sum --strict --quiet -c tools.sha256)
}
ln -s "$previous" "$dir/previous"
for name in cgrep measure bin upstream; do ln -s "../$name" "$dir/$name"; done
check
./measure --mixed "$previous" >"$dir/mixed.csv"
check
./measure --report-mixed <"$dir/mixed.csv"
ln -s "$dir" "$dir/current"
mv -Tf "$dir/current" walk
