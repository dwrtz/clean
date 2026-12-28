#!/bin/sh
# Each mutation changes only an extracted expression. The context hashes
# still match. It is the independent Lean contract that must now fail.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
clean=${CLEAN:-./build/clean}
export LEAN_PATH=${FRONT_LEAN_PATH:-"$PWD/build/current/verify:$PWD/build/current"}
cp toolchain/Loops.clean toolchain/Proc.clean toolchain/Bind.clean \
   toolchain/loops.c toolchain/proc.c toolchain/bind.c "$t/"
extract() {
    rm -f "$t/$1.lean"
    "$clean" bind "$t" "$1.clean" "$t/$1.lean"
}
# Reuse a reviewed expression site. A cast plus 64 leaves and 63
# operators fills the arena exactly. One more cast must fail.
cp examples/binding/Bindings.clean "$t/"
term() {
    sed "s/return image->base .*;/return $1;/" examples/binding/offsets.c > "$t/offsets.c"
    extract Bindings
}
reject_term() {
    if term "$1" > "$t/error" 2>&1 || ! grep -q "$2" "$t/error"; then
        cat "$t/error" >&2
        echo "Expected binder rejection for $2" >&2
        exit 1
    fi
}
chain=row
casts=row
for i in $(seq 1 63); do
    chain="$chain + 1U"
    casts="(uint32_t)$casts"
done
term "(uint64_t)$chain"
reject_term "(uint64_t)(uint32_t)$chain" 'expression too large'
term "$casts"
reject_term "(uint64_t)$casts" 'expression too deep'
term 18446744073709551615ULL
reject_term 18446744073709551616ULL 'out-of-range decimal literal'
check() {
    cat toolchain/FrontImports.lean "$t/Loops.lean" "$t/Proc.lean" \
        "$t/Bind.lean" toolchain/FrontProof.lean > "$t/Front.lean"
    "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$t/Front.lean"
}
for name in Loops Proc Bind; do extract "$name"; done
check
mutate() {
    sed "$3" "toolchain/$2.c" > "$t/$2.c"
    extract "$1"
    if check > "$t/log" 2>&1 || ! grep -q 'error:' "$t/log"; then
        cat "$t/log" >&2
        echo "Expected a Lean failure after $1 mutation" >&2
        exit 1
    fi
    cp "toolchain/$2.c" "$t/"
    extract "$1"
}
mutate Loops loops 's/v->used>=MAX_EXPR/v->used>MAX_EXPR/'
mutate Proc proc 's/unsigned child=depth+1/unsigned child=depth+0/'
mutate Bind bind 's/if (a>b) return a/if (a<b) return a/'
mutate Bind bind 's/(max-d)\/10/(max-d)\/9/'
echo "Checked host parser guards, decimal arithmetic and width inference"
