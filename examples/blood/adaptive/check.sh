#!/bin/sh
set -eu
set -- adaptive
. adaptive/attempt.sh
attempt overread brief adaptive.h 's/n < 513/n < 512/' 'guard permits a shifted overread'
attempt partial brief adaptive.h 's/i < 512/i < 511/' 'sample requires whole blocks'
attempt key brief adaptive.h 's/key\[1\]/key[5]/' 'sample reads beyond key
sample compares the wrong key byte'
attempt wrong brief adaptive.h 's/key\[1\]/key[3]/' 'sample compares the wrong key byte'
attempt skipped brief adaptive.h 's/five_pair(p, n, key)/five_pair(p+64, n-64, key)/' \
    'adaptive dispatch must round-trip and pass the full span'
attempt limit brief adaptive.h 's/pairs >= 4/pairs >= 9223372036854775808/' \
    'threshold exceeds signed literal range'
attempt header brief router.h 's/count_five five_pair/count_five five_first/' 'unrecognized header binding'
# The direct control never calls the endpoints variant. Even dead callees must verify.
attempt dead adaptive endpoints.h 's/incoming = pending;/incoming = 0;/' 'invalid five-byte callee'
for variant in adaptive brief wide ends hybrid; do
    attempt "$variant" "$variant"
done
case $(uname -m) in
    arm64|aarch64) sh adaptive/routes.sh "$root" ;;
esac
