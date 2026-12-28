#!/bin/sh
set -eu
test -f build/audited/verified
build/tune --list > build/candidates
test -s build/candidates
while read -r name; do
    sh tools/flatten.sh "$name" > "build/$name.inc"
    # Use the same compiler settings as the two SQLite libraries.
    "$HOST_CC" $NATIVE_FLAGS -Wall -Wextra -Werror -Ibuild "-DKERNEL=\"$name.inc\"" \
        -shared -Wl,-Bsymbolic tools/measure.c -o "build/$name.so"
    "$HOST_CC" $NATIVE_FLAGS -Wall -Wextra -Werror -Ibuild "-DKERNEL=\"$name.inc\"" \
        tests/edges.c -o "build/$name.edges"
    printf '%s ' "$name"
    "build/$name.edges"
done < build/candidates
(cd build && ./tune winner.txt > tuning.csv)
sh tools/patch.sh
