#!/bin/sh
# Apply the selected specialization to the pinned amalgamation.
set -eu
upstream=build/sqlite-amalgamation-3550000/sqlite3.c
winner=$(cat build/winner.txt)
build/tune --list | grep -Fxq "$winner"
test -f build/audited/verified
sh tools/flatten.sh "$winner" > build/selected.h
cmp "build/$winner.inc" build/selected.h
sed -n '/^static void lengthFunc(/,/^}/p' "$upstream" > build/extracted.c
cmp build/audited/source/original.c build/extracted.c
cat build/selected.h build/audited/source/replacement.c > build/function.inc
sed '/^static void lengthFunc(/,/^}/ {
  /^static void lengthFunc(/r build/function.inc
  d
}' "$upstream" > build/optimized.c
diff -u --label a/sqlite3.c --label b/sqlite3.c "$upstream" build/optimized.c > build/winner.diff ||
    test "$?" = 1
patch --batch --fuzz=0 -s -o build/replayed.c "$upstream" < build/winner.diff
cmp build/optimized.c build/replayed.c
