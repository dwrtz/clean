#!/bin/sh
# Recreate the exact predecessor on the same host for a historical rerun.
set -eu
out=$1
rev=6b00b58f8450c5307ba2a7cd4c36b9b0fb458292
git cat-file -e "$rev^{commit}" 2>/dev/null || {
    echo "Fetch the baseline with git fetch origin $rev" >&2
    exit 2
}
for f in query.c search.c cgrep.c cjq.c tree.h; do
    git show "$rev:examples/blood/$f" >"$out/$f"
done
for f in query.c search.c; do cmp "$out/$f" "build/verified/source/$f"; done
for tool in cgrep cjq; do
    threads=
    if test "$tool" = cgrep; then threads=-pthread; fi
    "${HOST_CC:-gcc}" -std=c17 -O3 -march=x86-64-v3 -Wall -Wextra -Werror \
        -Ibuild/verified "$out/$tool.c" $threads -o "$out/$tool-base"
done
