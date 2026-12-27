#!/bin/sh
# Bind the real vector header to the packed specialization and test mutations.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
header=examples/vector/vector.h
proof=examples/vector/Vector.lean
export REAL="${HOST_CC:-gcc}"
"$bin" machine --simd "$header" "$proof" "$t/good"
cmp "$t/good/packed.o" "$t/good/input-packed.o"
grep -q "'Translation.machine'" "$t/good/machine.log"
grep -q "'Translation.rounded'" "$t/good/machine.log"
test -s "$t/good/MachineProof.lean"
# Deliberately offset valid windows by a lane and check both end sentinels.
cat >"$t/run.c" <<'C'
void cl_packed4(const float *restrict, float *restrict, float);
int main(void) {
    _Alignas(16) float x[] = {0,2,-3,4,-5,0};
    _Alignas(16) float y[] = {42,1,2,3,4,77};
    const float expected[] = {42,5,-4,11,-6,77};
    cl_packed4(x+1,y+1,2);
    for (int i=0; i<6; ++i) if (y[i]!=expected[i]) return 1;
    return 0;
}
C
"$REAL" -std=c17 -O2 "$t/run.c" "$t/good/packed.o" -o "$t/run"
"$t/run"

# Keep the normal CLean translation intact. Substitute the exact same
# malformed specialization for both original and emitted packed probes.
export FAKE="$t/wrong.o"
cat >"$t/backend" <<'WRAPPER'
#!/bin/sh
set -eu
for arg in "$@"; do
    case "$arg" in
        */packed.o|*/input-packed.o) cp "$FAKE" "$arg"; exit ;;
    esac
done
exec "$REAL" "$@"
WRAPPER
chmod +x "$t/backend"
reject() {
    if HOST_CC="$2" "$bin" machine --simd "$3" "$4" "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted wrong packed code at $1" >&2; exit 1
    fi
    cmp "$t/$1/packed.o" "$t/$1/input-packed.o"
    grep -Fq 'Candidate.lean:' "$t/log" || { head -20 "$t/log"; exit 1; }
    test ! -e "$t/$1/MachineProof.lean"
}
assemble() {
    as --64 -o "$FAKE" <<ASM
.text
.globl cl_packed4
.type cl_packed4,@function
cl_packed4:
    movups (%rdi), %xmm1
    shufps \$$1, %xmm0, %xmm0
    movups (%rsi), %xmm2
    $2 %xmm0, %xmm1
    addps %xmm2, %xmm1
    movups %xmm1, ($3)
    ret
.size cl_packed4,.-cl_packed4
ASM
}
assemble 0 subps %rsi
reject operation "$t/backend" "$header" "$proof"
assemble 1 mulps %rsi
reject shuffle "$t/backend" "$header" "$proof"
assemble 0 mulps %rdi
reject destination "$t/backend" "$header" "$proof"
# A valid kernel and matching contract whose count excludes four.
sed 's/65536/3/g' "$header" >"$t/short.h"
sed 's/65536/3/g' "$proof" >"$t/Short.lean"
reject extent "$REAL" "$t/short.h" "$t/Short.lean"
echo 'Rejected changed SIMD arithmetic, shuffle, store and out-of-contract width'
