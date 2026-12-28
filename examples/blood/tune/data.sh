#!/bin/sh
set -eu
case "$1" in train|holdout|review|validation) ;; *) exit 2 ;; esac
cd build
mkdir -p "$1"
(cd "$1"; ../tune-data "$1")
if test "$1" = review; then
    sed -n 's@  holdout/\(.*json\)$@  review/\1@p' ../tune/inputs.sha256 | sha256sum -c -
else
    grep "  $1/" ../tune/inputs.sha256 | sha256sum -c -
fi
