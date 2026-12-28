#!/bin/sh
# Use the same compiler, flags, generated kernels and local libc for both
# versions. Fail if the scalar sources differ from the pinned baseline.
set -eu
rev=f705adf231f2db045095471a1776ad24c980514f
git cat-file -e "$rev^{commit}" 2>/dev/null || {
    echo "Fetch the baseline with git fetch origin $rev" >&2
    exit 2
}
mkdir -p build/before
for f in query.c search.c cgrep.c cjq.c tree.h; do
    git show "$rev:examples/blood/$f" >"build/before/$f"
done
for f in query.c search.c; do
    cmp "build/before/$f" "build/verified/source/$f"
done
