#!/bin/sh
# From examples/blood, pass a completed adaptive/check.sh evidence directory.
set -eu
for name in adaptive brief wide ends hybrid; do
    d=$1/$name
    test -f "$d/out/verified"
    (cd "$d/out/source"; sha256sum --quiet -c inputs.sha256)
    "${HOST_CC:-cc}" -std=c17 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
        -fno-sanitize-recover=all -fno-omit-frame-pointer -I"$d/out/source" \
        adaptive/routes.c -o "$d/routes"
    "$d/routes" "$name"
done
