#!/bin/sh
# Benchmark only after completing the full build and checking both libraries.
# Use a real second file for the A/A comparison so dlopen maps two engines.
set -eu
test -f build/release/verified
src=build/sqlite-amalgamation-3550000
cp build/upstream.so build/control.so
build/check ./build/upstream.so ./build/control.so
for run in repeat1 control repeat2; do
    lib=fast
    if [ "$run" = control ]; then lib=control; fi
    build/bench ./build/upstream.so "./build/$lib.so" "$src/sqlite3.c" "$src/sqlite3.h" > "build/$run.csv"
done
