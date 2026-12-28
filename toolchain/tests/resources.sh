#!/bin/sh
# Check the resources owned by a successful native verifier process.
# The recorder uses GNU ld wrapping, independently of the selected backend.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
set --
if test "${SANITIZE:-0}" = 1; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie
    export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=1:abort_on_error=1}"
fi
"${HOST_CC:-gcc}" "$@" -std=c17 -O2 -Wall -Wextra -Werror -fno-builtin \
    toolchain/*.c toolchain/tests/resources.c \
    -Wl,--wrap=main,--wrap=malloc,--wrap=free,--wrap=realpath \
    -Wl,--wrap=fopen,--wrap=tmpfile,--wrap=open_memstream,--wrap=fclose -o "$t/runner"
cp toolchain/tests/Lifetime.lean "$t/"
cat > "$t/check.clean" <<'PROJ'
module Resources.lean
source recorded events
append Lifetime.lean
require Lifetime sound discharged prefixSafe balanced observed
audit
PROJ
export CLEAN_VERIFY_DIR="$PWD/build/current/verify"
CLEAN_EVENTS="$t/events" "$t/runner" verify toolchain/self.clean "$t/self"
test -s "$t/self/verified"
./build/clean verify "$t/check.clean" "$t/replay"
test -s "$t/replay/verified"
echo "Lifetime proof accepted $(wc -c < "$t/events") acquisition and release events"

# A missing release, an unowned release and two live acquisitions of
# one slot must all fail in the theorem about the supplied trace.
for broken in A a AAaa; do
    printf '%s' "$broken" >"$t/events"
    if ./build/clean verify "$t/check.clean" "$t/$broken" >"$t/log" 2>&1; then
        echo "Accepted invalid lifetime trace $broken" >&2; exit 1
    fi
    grep -q 'Resources.lean:.*error:' "$t/log" || { head "$t/log"; exit 1; }
    test ! -e "$t/$broken/verified"
done
echo 'Lifetime proof rejected leaks, unowned releases and duplicate acquisitions'
