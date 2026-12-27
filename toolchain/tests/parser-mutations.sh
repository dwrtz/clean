#!/bin/sh
# A broken toolchain must not count as a successful negative control.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
./build/clean parser toolchain/cursor.h toolchain/parser.h "$tmp/pass"
cmp "$tmp/pass/cursor.h" toolchain/cursor.h
cmp "$tmp/pass/parser.h" toolchain/parser.h
cmp "$tmp/pass/ParserCertificate.lean" build/ParserCertificate.lean

reject_edit() {
    name=$1
    cp toolchain/cursor.h toolchain/parser.h "$tmp/"
    sed "$3" "toolchain/$2.h" > "$tmp/$2.h"
    if cmp -s "toolchain/$2.h" "$tmp/$2.h"; then
        echo "Missing edit site for $name" >&2
        exit 1
    fi
    if ./build/clean parser "$tmp/cursor.h" "$tmp/parser.h" "$tmp/$name" > "$tmp/log" 2>&1; then
        echo "Accepted altered $name" >&2
        exit 1
    fi
    if ! grep -Fq "⊢ $2 = CLean.$4.source" "$tmp/log"; then
        cat "$tmp/log" >&2
        exit 1
    fi
    test ! -e "$tmp/$name/cursor.h"
    test ! -e "$tmp/$name/parser.h"
    echo "Rejected parser edit $name"
}
reject_edit read cursor 's/ahead >= c->size/ahead > c->size/' Cursor
reject_edit wrap cursor 's/c->pos + count;/c->pos + count + 1;/' Cursor
reject_edit literal cursor 's/if (c->data\[c->pos + i\]/if (c->data[c->pos]/' Cursor
reject_edit stalled parser "s/consume(s,1,'W')/consume(s,0,'W')/" ParserControl
reject_edit suffix parser 's/"ULL",3/"ULL",2/' ParserControl
reject_edit operator parser 's/op>=256 ? 2 : 1/op>=256 ? 1 : 2/' ParserControl
reject_edit depth parser 's/expr(s,right,child)/expr(s,right,budget)/' ParserControl
reject_edit nul parser 's/!c \&\& s->in.pos<s->in.size/!c \&\& s->in.pos>s->in.size/' ParserControl

# Break instructions shared by the renderer and the proof. This checks
# semantic obligations even when someone changes both source spellings.
reject_semantics() {
    sed "$2" "toolchain/verify/$1.lean" > "$tmp/Bad.lean"
    if LEAN_PATH=build/verify "${LEAN:-lean}" -j2 -DwarningAsError=true "$tmp/Bad.lean" > "$tmp/log" 2>&1 ||
        ! grep -Fq "$3" "$tmp/log"; then
        cat "$tmp/log" >&2
        exit 1
    fi
    echo "Lean rejected $4"
}
reject_semantics Cursor 's/⟨false, .gt, .ge⟩/⟨false, .gt, .gt⟩/' \
    'omega could not prove' 'read past the last byte'
reject_semantics ParserControl 's/def whitespace := byte 1/def whitespace := byte 0/' \
    'program.move.safe = true' 'zero-width whitespace'
reject_semantics ParserControl 's/let eat := operator 2 1/let eat := operator 2 0/' \
    'expression.move.safe = true' 'zero-width operator'
