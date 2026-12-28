#!/bin/sh
# Give the installed compiler its own sources and a C backend, with no
# seed, project build script, existing Lean modules or archived tooling.
set -eu
root=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/bin" "$t/build" "$t/toolchain"
cp build/clean "$t/build/clean"
cp toolchain/*.[ch] toolchain/*.lean toolchain/*.clean "$t/toolchain/"
cp -R toolchain/verify "$t/toolchain/"
for exe in as ld objdump sha256sum; do
    ln -s "$(command -v "$exe")" "$t/bin/$exe"
done
compiler=${CC:-${FTLC:-ftlc}}
CC=$(command -v "$compiler")
# Keep custom FTLC names identifiable after resolving the private PATH.
if test "$compiler" = "${FTLC:-ftlc}"; then export FTLC="$CC"; fi
PROVER=$(command -v "${LEAN:-lean}")
LEAN="$root/toolchain/tests/proof-only.sh"
if test -e build/current/Scalar/MachineProof.lean; then
    set -- --machine
    HOST_CC=$(command -v "${HOST_CC:-gcc}")
    export HOST_CC
else
    set --
fi
export CC PROVER LEAN
(
    cd "$t"
    PATH="$t/bin" ./build/clean bootstrap "$@"
    cmp build/clean "$root/build/clean"
    cmp build/Translation.lean "$root/build/Translation.lean"
    cmp build/bytes.h "$root/build/bytes.h"
    cmp build/bytes/Translation.lean "$root/build/bytes/Translation.lean"
    cmp build/current/Release.lean "$root/build/current/Release.lean"
    if test "$#" -gt 0; then
        for mod in Scalar Bytes Policy; do
            cmp "build/current/$mod/MachineProof.lean" "$root/build/current/$mod/MachineProof.lean"
        done
    fi
    test ! -e build/seed
    test ! -e build/verify/Main.lean
    # A checker failure must leave the installed compiler untouched.
    LEAN=/nonexistent/lean
    if PATH="$t/bin" ./build/clean bootstrap "$@" >fail.log 2>&1; then exit 1; fi
    cmp build/clean "$root/build/clean"
    set -- build/bootstrap.*
    test ! -e "$1"
)
echo 'Installed compiler reproduced itself without a seed or build scripts'
