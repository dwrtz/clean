#!/bin/sh
set -eu
bin=${1:-./build/clean}
src=examples/channel
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
"$bin" verify "$src/project.clean" "$t/proof"
"${CC:-${FTLC:-ftlc}}" -std=c17 -O3 -pthread -Wall -Wextra -Werror "$src/main.c" -o "$t/run"
"$t/run"

# A bound expression edit reaches Lean. Changing ordering outside the
# reviewed sites must instead invalidate the surrounding context digest.
mkdir "$t/edited"
cp "$src"/*.lean "$src"/*.clean "$t/edited/"
reject() {
    sed "$2" "$src/channel.h" >"$t/edited/channel.h"
    if "$bin" verify "$t/edited/project.clean" "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted SPSC mutation $1" >&2; exit 1
    fi
    grep -Fq "$3" "$t/log" || { head -15 "$t/log"; exit 1; }
}
reject overfill 's/w-r < CHANNEL_CAP/w-r <= CHANNEL_CAP/' 'CheckedChannel.lean:'
reject slot 's/index=r % CHANNEL_CAP/index=r % 7ULL/' 'CheckedChannel.lean:'
reject ordering 's/memory_order_acquire/memory_order_relaxed/' 'unreviewed C context'
echo 'Rejected SPSC guard, slot and memory-order changes'
