#!/bin/sh
# The seed compiler is trusted only for the first build. Stage 1 and stage 2
# compile the same inputs using their own scanner and checked word functions.
set -eu
mkdir -p build
work=$(mktemp -d build/bootstrap.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cc=${CC:-cc}
set -- toolchain/frontend.c toolchain/driver.c toolchain/map.c toolchain/audio.c
"$cc" -std=c17 -O2 -g0 -Wall -Wextra -Werror -include toolchain/checked.h \
    -c toolchain/checked.c -o "$work/seed.o"
"$cc" -std=c17 -O2 -g0 -Wall -Wextra -Werror "$work/seed.o" "$@" -o "$work/seed"
for stage in first second; do
    if [ "$stage" = first ]; then driver="$work/seed"; else driver="$work/first/clean"; fi
    "$driver" build toolchain/checked.c toolchain/Contracts.lean "$work/$stage" "$@"
    "$cc" -std=c17 -Wall -Wextra -Werror -include toolchain/checked.h \
        -fsyntax-only "$work/$stage/checked.c"
done
for file in checked.c Checked.lean audit.log checked.o clean; do
    cmp "$work/first/$file" "$work/second/$file"
done
cp "$work/second/Checked.lean" "$work/second/checked.c" "$work/second/audit.log" build/
mv "$work/second/clean" build/clean
echo "Bootstrap passed. Successive generated C, Lean, audits, objects and executables agree."
