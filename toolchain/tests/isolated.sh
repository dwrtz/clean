#!/bin/sh
# Linux regression check. Restrict PATH for all builds, proof checks, and tests.
# This is a dependency check, not a security sandbox.
set -eu
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
for tool in sh make as ld ln cc gcc ar nm cmp mkdir cp mv rm cat tr sed grep mktemp sha256sum dirname head wc cut env; do
    ln -s "$(command -v "$tool")" "$bin/$tool"
done
LEAN=$(command -v "${LEAN:-lean}")
CC=$(command -v "${CC:-cc}")
PATH=$bin
export LEAN CC PATH
if command -v python || command -v python3; then exit 1; fi
make -B check
