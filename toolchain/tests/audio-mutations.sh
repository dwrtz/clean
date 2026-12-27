#!/bin/sh
# Run from the repository root. Only the temp copy is mutated.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/examples/audio/proof" "$tmp/toolchain"
cp -R examples/audio/src examples/audio/include "$tmp/examples/audio/"
cp examples/audio/proof/*.lean "$tmp/examples/audio/proof/"
cp toolchain/*.lean "$tmp/toolchain/"
cat > "$tmp/harness.c" <<'C'
int clean_audio(const char *);
int main(void) { return clean_audio("Check.lean"); }
C
"${CC:-${FTLC:-ftlc}}" -std=c17 -Wall -Wextra -Werror -O2 toolchain/audio.c "$tmp/harness.c" -o "$tmp/extract"
cd "$tmp"
src=examples/audio/src/async_stream.inc
cp "$src" original.inc

# A broken Lean installation or baseline must not pass as a successful rejection.
./extract
"${LEAN:-lean}" -j2 -DwarningAsError=true Check.lean > baseline.log
grep -q "'AsyncC.pull'" baseline.log
grep -q "'AsyncC.push_admission'" baseline.log
mv Check.lean baseline.lean

reject_proof() {
    sed "$1" original.inc > "$src"
    ./extract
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

# Unsupported expressions and unreviewed control flow must fail before Lean.
for edit in 's/read+=n;/read+=n\&1;/' 's/offset+=m;/offset+=m+1;/' \
            's/cap-(uint32_t)(w-r)/cap-(uint32_t)(r-w)/' ; do
    sed "$edit" original.inc > "$src"
    if ./extract 2> rejection.log || test -e Check.lean; then
        echo "Extractor accepted $edit" >&2
        exit 1
    fi
    echo "Extractor rejected $edit"
done
