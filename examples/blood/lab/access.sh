#!/bin/sh
# Verify the observation model and run its separate native diagnostic.
set -eu
job=$(mktemp -d build/access.XXXXXXXX)
trap 'rm -rf "$job"' EXIT
cp lab/Access.lean lab/demand.c "$job/"
(
    cd "$job"
    sha256sum Access.lean demand.c >inputs.sha256
    hash=$(sha256sum inputs.sha256)
    cat >run.clean <<EOF
manifest ${hash%% *} inputs.sha256
module Access.lean
append Access.lean
require CLean.Access added necessary distinct lower
audit
EOF
)
"${CLEAN:-../../build/clean}" verify "$job/run.clean" "$job/out"
test -f "$job/out/verified"
"${HOST_CC:-gcc}" -std=c17 -Wall -Wextra -Werror -O3 "$job/out/source/demand.c" -o "$job/demand"
(cd build && "./${job#build/}/demand") >"$job/demand.csv"
check() {
    rows=$(awk -F, -v id="$1" '$1==id {print $3}' "$job/demand.csv")
    test "$rows" = "$("${RG:-rg}" --no-config -a -F -j1 -c "$2" "$3")"
}
check arch_count 'Architecture: ' build/independent/Packages
check lib_count lib build/independent/Packages
check error_count ERROR build/independent/edge.log
check literal ERROR build/corpus/log50m.txt
mv "$job/demand.csv" build/demand.csv
cat build/demand.csv
