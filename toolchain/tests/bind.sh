#!/bin/sh
# Exercise a standalone C file whose expressions have no special compiler support.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clean=${CLEAN:-./build/clean}
CC=${CC:-${FTLC:-ftlc}}
LEAN=${LEAN:-lean}
cp -R examples/binding "$tmp/project"
project=$tmp/project
cp "$project/offsets.c" "$tmp/original.c"
cp "$project/Bindings.clean" "$tmp/original.clean"

bind() {
    rm -f "$tmp/Terms.lean"
    "$clean" bind "$project" Bindings.clean "$tmp/Terms.lean"
}

check() {
    "$LEAN" -j2 -DwarningAsError=true "$tmp/Check.lean"
}

"$clean" verify "$project/project.clean" "$tmp/verified"
test -s "$tmp/verified/verified"

# Check the same large pixel offset natively and in Lean. If the cast is
# dropped, multiplying 65536 * 65536 wraps before the addition to base.
cat > "$project/test.c" <<'C'
#include "offsets.c"
int main(void) {
    struct image i = {7, 65536};
    return pixel_offset(&i, 65536, 2) != 4294967305ULL ||
           pixel_offset(&i, 1, 65536) != UINT64_MAX;
}
C
"$CC" -std=c17 -Wall -Wextra -Werror -O2 "$project/test.c" -o "$tmp/check"
"$tmp/check"
bind
cat "$tmp/Terms.lean" "$project/Offsets.lean" > "$tmp/Check.lean"
echo 'example : Offsets.offset 7 65536 65536 2 = 4294967305 := by decide' >> "$tmp/Check.lean"
check
sed 's/(uint64_t)row/row/' "$tmp/original.c" > "$project/offsets.c"
bind
cp "$tmp/Terms.lean" "$tmp/Check.lean"
echo 'example : Offsets.offset 7 65536 65536 2 = 9 := by decide' >> "$tmp/Check.lean"
check
cat "$tmp/Terms.lean" "$project/Offsets.lean" > "$tmp/Check.lean"
if check > "$tmp/log" 2>&1 || ! grep -q 'error: Tactic' "$tmp/log"; then
    cat "$tmp/log" >&2
    echo "Expected Lean to reject narrow multiplication" >&2
    exit 1
fi

# Explicit widths, left associativity, comparisons and nonzero constants.
sed -e 's/>=/!=/' -e 's/row \* image->stride + column/row * 5u \/ 2ULL - column - 1 + image->stride % 5u/' \
    "$tmp/original.c" > "$project/offsets.c"
bind
cp "$tmp/Terms.lean" "$tmp/Check.lean"
cat >> "$tmp/Check.lean" <<'LEAN'
example : Offsets.offset 3 5 10 2 = 12 := by decide
example : Offsets.outside 5 9 := by unfold Offsets.outside; decide
LEAN
check

reject() {
    if bind > "$tmp/log" 2>&1 || ! grep -q 'clean:' "$tmp/log"; then
        cat "$tmp/log" >&2
        echo "Expected binding rejection for $1" >&2
        exit 1
    fi
}
for edit in \
    's/return UINT64_MAX/return 0/' \
    's/row \* image->stride/row * image->strideX/' \
    's/row \* image->stride/row % 0U/' \
    's/row \* image->stride/row \/ column/' \
    's/row \* image->stride/row++/' \
    's/row \* image->stride/row \& column/' \
    's/row \* image->stride/row + 2foo/' \
    's/row \* image->stride/row + (1 - 2)/' \
    's/row \* image->stride/row + 010/' \
    's/row \* image->stride/row + 4294967296U/' \
    's/row \* image->stride/row + 18446744073709551616ULL/' \
    's/row \* image->stride/row + func(column)/' \
    's/row \* image->stride/(row >= column)/' ; do
    sed "$edit" "$tmp/original.c" > "$project/offsets.c"
    reject "$edit"
done
cp "$tmp/original.c" "$project/offsets.c"
printf '\000' >> "$project/offsets.c"
reject binary
cp "$tmp/original.c" "$project/offsets.c"
for edit in 's/namespace Offsets/namespace bad.name/' \
            's/u32:row/u16:row/' 's/u32:row/u32:row u32:row/' \
            's/u32:row/u32:row=stride/' 's/u32:row/u32:row=4294967296/' \
            's/u64 offset/u64 outside/' 's/^context .*//'; do
    sed "$edit" "$tmp/original.clean" > "$project/Bindings.clean"
    reject "$edit"
done
cp "$tmp/original.clean" "$project/Bindings.clean"
rm "$project/offsets.c"
ln -s "$tmp/original.c" "$project/offsets.c"
reject symlink
echo "Typed C bindings and proof mutations passed"
