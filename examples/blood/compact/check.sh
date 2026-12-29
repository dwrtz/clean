#!/bin/sh
set -eu
set -- compact
. adaptive/attempt.sh
attempt swapped first adaptive.h 's/vpaddq_u8(lo, hi)/vpaddq_u8(hi, lo)/' \
    'packed high half must follow the low half'
attempt overread first adaptive.h 's/n - i >= 5/n - i >= 4/' \
    'tail must visit exactly the legal starts'
attempt missed all adaptive.h 's/n - i >= 5/n - i >= 6/' \
    'tail must visit exactly the legal starts'
attempt lost first adaptive.h 's/incoming = pending;/incoming = 0;/' \
    'incoming borrow must propagate'
attempt final all adaptive.h 's/return total + pending;/return total + 0;/' \
    'pending line must count at the last legal start'
attempt key first_reverse adaptive.h 's/p + i + 4/p + i + 5/' \
    'probe exceeds five-byte span
probe compares the wrong key byte
probes must cover every key byte'
attempt unchecked all_reverse adaptive.h 's/#define count_five five_compact/#define count_five five_ends/' \
    'compact scan and selector must round-trip'
for variant in adaptive first all first_reverse all_reverse; do
    attempt "$variant" "$variant"
done
case $(uname -m) in
    arm64|aarch64)
        for name in first all first_reverse all_reverse; do
            d=$root/$name
            (cd "$d/out/source"; sha256sum --quiet -c inputs.sha256)
            "$cc" -std=c17 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
                -fno-sanitize-recover=all -fno-omit-frame-pointer -I"$d/out/source" \
                compact/boundary.c -o "$d/boundary"
            "$d/boundary"
        done
        ;;
esac
