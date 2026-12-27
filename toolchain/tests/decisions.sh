#!/bin/sh
# The bootstrap proves the original decision functions. Reuse its real
# contracts and cl_prec dependency for a single deliberately broken build.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
out="$tmp/result"

# Stop at equal precedence, confuse arithmetic with comparisons, and
# encode Lean's <= as >= by changing the final UTF-8 byte.
sed -n '
    /^#include/p
    /^uint64_t cl_prec(/,/^}/p
    /^uint64_t cl_bind(/,/^}/ {
        s/prec < floor/prec <= floor/
        p
    }
    /^uint64_t cl_test(/,/^}/ {
        s/prec == 5ULL/prec == 6ULL/
        p
    }
    /^uint64_t cl_spelling(/,/^}/ {
        /op == 316ULL/s/164ULL/165ULL/
        p
    }
' toolchain/checked.c > "$tmp/mutant.c"
sed -n '
    /^theorem cl_prec_spec /,/^$/p
    /^theorem cl_bind_spec /,/^$/p
    /^theorem cl_test_spec /,/^$/p
    /^private def octets /,/^$/p
    /^theorem cl_spelling_spec /,/^$/p
' toolchain/Contracts.lean > "$tmp/Contracts.lean"

fail() {
    echo "Decision test failed at $1" >&2
    cat "$tmp/log" >&2
    exit 1
}
status=0
./build/clean build "$tmp/mutant.c" "$tmp/Contracts.lean" "$out" >"$tmp/log" 2>&1 || status=$?
[ "$status" -eq 1 ] || fail 'build exit status'
grep -Fq "declarations in $out/Translation.lean" "$tmp/log" || fail 'translation proof'

# Require the expected failing goals and their named audits. Lean inserts
# sorryAx for incomplete proofs while reporting the remaining errors.
grep -Fq '⊢ 1 < floor' "$out/audit.log" || fail cl_bind
grep -Fq '⊢ cl_test (cl_prec (UInt64.ofNat CLean.Op.lt.code))' "$out/audit.log" || fail cl_test
grep -Fq 'octets (cl_spelling (UInt64.ofNat CLean.Op.le.code)' "$out/audit.log" || fail cl_spelling
for fn in cl_bind cl_test cl_spelling; do
    grep -q "^'${fn}_spec' .*sorryAx" "$out/audit.log" || fail "${fn}_spec"
done
for file in input.o checked.o clean; do
    test ! -e "$out/$file" || fail "$file"
done
echo 'Contracts rejected incorrect binding, comparison classification and operator spelling'
