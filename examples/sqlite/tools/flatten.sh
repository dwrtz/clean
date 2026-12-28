#!/bin/sh
# Inline the audited files into one standalone header for both the search
# and SQLite. Give CLean's generated helpers internal linkage.
set -eu
dir=build/audited
test -f "$dir/verified"
test -f "$dir/source/$1.h"
sed 's/^uint64_t cl_/static inline uint64_t cl_/' "$dir/Tail/checked.c" > build/helpers.inc
sed '/^#include "lanes.h"$/ {
r build/audited/source/lanes.h
d
}
/^#include "Tail\/checked.c"$/ {
r build/helpers.inc
d
}' "$dir/source/kernel.h" > build/body.inc
sed '/^#include "kernel.h"$/ {
r build/body.inc
d
}' "$dir/source/$1.h"
