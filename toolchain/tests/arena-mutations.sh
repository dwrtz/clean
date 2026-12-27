#!/bin/sh
# Verify the header that will actually be included, before it is compiled.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
original=toolchain/arena.h

# The theorem is parametric in the record capacity.
sed 's/CL_CAPACITY 512u/CL_CAPACITY 7u/' "$original" > "$tmp/small.h"
./build/clean arena "$tmp/small.h" "$tmp/small"
cmp "$tmp/small.h" "$tmp/small/arena.h"
grep -Fq 'Certified header 7' "$tmp/small/ArenaCertificate.lean"

reject_edit() {
    out="$tmp/$1"
    sed "$2" "$original" > "$tmp/edit.h"
    if cmp -s "$tmp/edit.h" "$original"; then
        echo "Missing arena mutation site for $1" >&2
        exit 1
    fi
    if ./build/clean arena "$tmp/edit.h" "$out" > "$tmp/log" 2>&1; then
        echo "Accepted altered arena $1" >&2
        exit 1
    fi
    if ! grep -Fq "${3:-⊢ header = CLean.ArenaC.source 512}" "$tmp/log"; then
        cat "$tmp/log" >&2
        exit 1
    fi
    test ! -e "$out/arena.h"
    echo "Rejected arena edit $1"
}

reject_edit full 's/i >= CL_CAPACITY/i > CL_CAPACITY/'
reject_edit store-index 's/nodes\[i\] = n/nodes[i + 1u] = n/'
reject_edit stale-read 's/i >= a->used/i > a->used/'
reject_edit forward-child 's/n.y >= i/n.y > i/'
reject_edit child-limit 's/n->x, i, visit/n->x, limit, visit/'
reject_edit order 's/visit(ctx, n, 2u)/visit(ctx, n, 1u)/'
reject_edit reset 's/a->used = 0u/a->used = 1u/'
reject_edit terminator 's/text\[i + 1u\]/text[i + 2u]/'
reject_edit args 's/i >= CL_ARGS/i > CL_ARGS/'
reject_edit count 's/a->used = i + 1u/a->used = i + 2u/'
reject_edit zero 's/CL_CAPACITY 512u/CL_CAPACITY 0u/' 'invalid arena capacity'
reject_edit overflow 's/CL_CAPACITY 512u/CL_CAPACITY 4294967296u/' 'invalid arena capacity'

# Change the instructions shared by rendering and execution. These must
# break their safety or refinement proofs even if the C spelling follows.
reject_instruction() {
    sed "$2" "toolchain/verify/$1.lean" > "$tmp/Bad.lean"
    if LEAN_PATH=build/verify "${LEAN:-lean}" -j2 -DwarningAsError=true "$tmp/Bad.lean" > "$tmp/log" 2>&1 ||
       ! grep -Fq "$3" "$tmp/log"; then
        cat "$tmp/log" >&2
        exit 1
    fi
    echo "Lean rejected $4"
}
reject_instruction ArenaOps 's/def full : Rel := .ge/def full : Rel := .gt/' \
    'omega could not prove' 'late capacity guard'
reject_instruction ArenaOps 's/def nondecreasing : Rel := .ge/def nondecreasing : Rel := .gt/' \
    'omega could not prove' 'non-decreasing recursive rank'
reject_instruction ArenaOps 's/⟨.x, 1, .ge/⟨.y, 1, .ge/' \
    '⊢ (if 3 ≤ n.arity.toNat then' 'wrong traversal edge'
reject_instruction Names 's/.ge .i .last, .i, .next⟩/.ge .i .last, .i, .i⟩/' \
    'PutSafe s i c' 'overwritten identifier character'
