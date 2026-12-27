#!/bin/sh
# Run from the repository root. Only the temp copy is mutated.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clean=$PWD/build/clean
clean=${CLEAN:-$clean}
case $clean in /*) ;; *) clean=$PWD/$clean ;; esac
cp -R examples/audio/src examples/audio/include examples/audio/proof "$tmp/"
cp examples/audio/project.clean "$tmp/"
cd "$tmp"
src=src/async_stream.inc
cp "$src" original.inc

extract() {
    rm -f defs.lean Check.lean
    "$clean" bind . proof/Bindings.clean defs.lean || return 1
    cat proof/Async.lean defs.lean proof/AudioBridge.lean proof/Buffer.lean > Check.lean
    printf '\n#print axioms AsyncC.pull\n#print axioms AsyncC.push_admission\n' >> Check.lean
}
# A broken Lean installation or baseline must not pass as a successful rejection.
extract
"${LEAN:-lean}" -j2 -DwarningAsError=true Check.lean > baseline.log
grep -q "'AsyncC.pull'" baseline.log
grep -q "'AsyncC.push_admission'" baseline.log
mv Check.lean baseline.lean

reject_proof() {
    sed "$1" original.inc > "$src"
    extract
    if cmp -s Check.lean baseline.lean; then echo "No binding for $1" >&2; exit 1; fi
    if "${LEAN:-lean}" -j2 -DwarningAsError=true Check.lean > rejection.log 2>&1; then
        echo "Proof accepted $1" >&2
        exit 1
    fi
    grep -Eq 'error: (Tactic .* failed|Type mismatch|.* tactic failed)' rejection.log || { cat rejection.log >&2; exit 1; }
    rm Check.lean
    echo "Proof rejected $1"
}
reject_proof 's/clock\.r=end%FRAME_UNIT;/clock.r=0;/'
reject_proof 's/read+=n;/read+=n+1;/'
reject_proof 's/z->phase+z->step\*m/z->phase+z->step*m+FRAME_UNIT/'
reject_proof 's/if (n>z->before)/if (n>=z->before)/'
reject_proof 's/if (n>cap-/if (n>=cap-/'
reject_proof 's/cap-(uint32_t)(w-r)/cap-(uint32_t)(r-w)/'

# Unsupported expressions and unreviewed control flow must fail before Lean.
for edit in 's/read+=n;/read+=n\&1;/' 's/offset+=m;/offset+=m+1;/' \
            's/clock\.r=end%FRAME_UNIT;/clock.r=end%0;/' ; do
    sed "$edit" original.inc > "$src"
    if extract 2> rejection.log || test -e Check.lean; then
        echo "Extractor accepted $edit" >&2
        exit 1
    fi
    echo "Extractor rejected $edit"
done

cp original.inc "$src"
cp include/cl48_async.h original.h
printf '\n/* Unreviewed change */\n' >> include/cl48_async.h
if extract 2> rejection.log || ! grep -q 'unreviewed C context' rejection.log; then
    echo "Missing digest check for ABI input" >&2
    exit 1
fi

mv original.h include/cl48_async.h

# A duplicate channel is still memory-safe. Only the transfer contract
# should fail, after the unchanged general bounds certificate succeeds.
sed 's/in\[i \* 2u + 1u\]/in[i * 2u]/' src/transfers.h > altered.h
mv altered.h src/transfers.h
if "$clean" verify project.clean proofs >transfer.log 2>&1; then
    echo "Accepted wrong stereo channel" >&2; exit 1
fi
grep -q "'Translation.verified'" proofs/transfers/translation.log
grep -q 'transfers\.lean:.*error:' transfer.log || { head -15 transfer.log; exit 1; }
test ! -e proofs/transfers/checked.h
test ! -e proofs/transfers/checked.o
echo 'Rejected incorrect stereo lane after translation verification'
