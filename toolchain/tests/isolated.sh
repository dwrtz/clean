#!/bin/sh
# Restrict PATH for all builds, proof checks, and tests.
# This is a dependency check, not a security sandbox.
set -eu
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
suite=check
extra=
if test "$(uname -s)" = Darwin; then
    suite=check-apple
    extra="basename uname"
    echo "Running the Apple suite without Linux self-host and ELF checks"
fi
for tool in sh make as ld ln ar nm objdump dd cmp mkdir cp mv rm cat tr sed grep mktemp chmod sha256sum seq dirname head wc cut env $extra; do
    ln -s "$(command -v "$tool")" "$bin/$tool"
done
LEAN=$(command -v "${LEAN:-lean}")
FTLC=${FTLC:-ftlc}
CC=${CC:-$FTLC}
if test "$CC" = "$FTLC"; then FTLC=$(command -v "$FTLC"); fi
CC=$(command -v "$CC")
HOST_CC=$(command -v "${HOST_CC:-gcc}")
PATH=$bin
export PATH
if command -v python || command -v python3; then exit 1; fi
make -B "$suite" LEAN="$LEAN" CC="$CC" FTLC="$FTLC" HOST_CC="$HOST_CC"
