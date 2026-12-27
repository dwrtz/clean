#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CC:-${FTLC:-ftlc}}" -std=c17 -O2 -Wall -Wextra -Werror -Itoolchain \
    toolchain/tests/cursor.c toolchain/frontend.c toolchain/checked.c -o "$tmp/cursor"
"$tmp/cursor"
