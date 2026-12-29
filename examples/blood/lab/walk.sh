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
if test "${1:-}" = --skew; then
    # Keep this synthetic diagnostic outside the benchmark inputs. Its
    # only populated directory spans several getdents batches.
    (
        cd "$dir"
        mkdir -p skew/full
        seq 1 19 | xargs -I% mkdir skew/%
        awk 'BEGIN {
            row=sprintf("%0127d\n",0)
            for(i=0;i<768;++i) {
                file=sprintf("skew/full/%04d",i)
                printf "Lineage NEEDLE_A %d\n",i >file
                for(j=0;j<512;++j) printf "%s",row >file
                close(file)
            }
        }'
        ./measure --skew "$previous" >skew.csv
        ./measure --report-skew <skew.csv
    )
fi
check
./measure --report-mixed <"$dir/mixed.csv"
ln -s "$dir" "$dir/current"
mv -Tf "$dir/current" walk
