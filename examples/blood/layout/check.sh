#!/bin/sh
# Run from examples/blood. attempt() rehashes all inputs for every edit.
set -eu
set -- layout
. adaptive/attempt.sh
attempt pairwise pairwise
attempt control packed
attempt carry pairwise packed.h 's/incoming = pending;/incoming = 0;/' \
    'packed scan must propagate the incoming borrow'
attempt overread pairwise packed.h 's/p + i + j)/p + i + j + 1)/' \
    'shifted read must fit the final legal vector'
attempt order pairwise adaptive.h 's/vpaddq_u8(lo, hi)/vpaddq_u8(hi, lo)/' \
    'packed high half must follow the low half
packed scan requires low half first'
attempt missing pairwise packed.h 's/total, pending);/total, 0);/' \
    'packed scan must round-trip'
