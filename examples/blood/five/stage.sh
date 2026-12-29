#!/bin/sh
# Build the timed five-byte dispatch separately, leaving build/cgrep untouched.
set -eu
test "$(uname -m)" = arm64 || { echo 'Requires Apple Silicon' >&2; exit 1; }
export CLEAN=$(realpath "${CLEAN:-../../build/clean}")
mkdir -p build
trial=$(mktemp -d "$PWD/build/five-cli.XXXXXXXX")
ln -s "$(realpath ../../toolchain)" "$trial/toolchain"
d=$trial/examples/blood
mkdir -p "$d/five" "$d/tune"
cp ./*.lean ./*.c ./*.h ./*.clean Makefile verify.sh "$d/"
cp tune/build.sh tune/defaults "$d/tune/"
cp five/confirm.py five/optimize.json five/test.c five/*.h "$d/five/"
if test -n "${FIVE_RUN:-}"; then
    # The optimizer recomputes the decision and checks every local artifact.
    python3 ../../toolchain/optimize.py --replay "$FIVE_RUN" >/dev/null
    name=$(jq -er '.result | select(.challenger) |
        if .decision == "PROMOTE" then .challenger else "incumbent" end' "$FIVE_RUN/run.json")
    src=$FIVE_RUN/$name/input
    cp "$src/five_neon.h" "$src/FiveAgent.lean" "$src/FiveProof.lean" "$d/"
    # Require the owner policy and remaining inputs to match before compilation.
    PYTHONPATH="$d/five" python3 -B -c \
        'import confirm, sys; confirm.selected(confirm.Path(sys.argv[1]), False)' "$FIVE_RUN"
fi
# Replay the original trial against its pre-promotion dispatch.
if grep -q '#include "router.h"' "$d/cgrep.c"; then
    patch -s -R -F 0 "$d/cgrep.c" <adaptive/dispatch.patch
fi
patch -s -F 0 "$d/cgrep.c" <five/dispatch.patch
make -C "$d" HOST_CC=clang FIVE_TRIAL=1 build/cgrep
echo "Trial CLI in $d/build/cgrep"
