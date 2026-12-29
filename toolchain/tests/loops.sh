#!/bin/sh
# Exercise the normal build entry point and both levels of verification.
set -eu
bin="$PWD/build/clean"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LEAN_PATH="$PWD/build/verify"
"$bin" build examples/buffers.h examples/Buffers.lean "$t/app" examples/buffers_main.c
"$t/app/clean"
# Require both kernels, a probe-free executable and a measurable difference
# in generated code when compaction selects the wrong lane.
cc=${CC:-${FTLC:-ftlc}}
darwin=
symbol=
if test -x /usr/bin/sw_vers; then darwin=-D_DARWIN_C_SOURCE; symbol=_; fi
compile() { "$cc" $darwin -std=c17 -O2 -g0 -Wall -Wextra -Werror "$@"; }
if test -f "$t/app/input.s"; then
    code=s
    grep -q '^cl_compact:$' "$t/app/input.s"
    grep -q '^cl_clear:$' "$t/app/input.s"
    # FTLC strips symbols. Compare the entire program to a plain host build.
    compile -include examples/buffers.h examples/buffers_main.c -o "$t/plain"
    cmp "$t/app/clean" "$t/plain"
    sed 's/ + 1u//' examples/buffers.h | compile -x c -S - -o "$t/wrong.s" -Dstatic= -Dinline=
    grep -q '^cl_compact:$' "$t/wrong.s"
else
    code=o
    nm "$t/app/checked.o" >"$t/symbols"
    grep -q " ${symbol}clean_probe_0$" "$t/symbols"
    grep -q " ${symbol}clean_probe_1$" "$t/symbols"
    nm "$t/app/clean" >"$t/symbols"
    if grep -q " ${symbol}clean_probe_" "$t/symbols"; then exit 1; fi
    sed 's/ + 1u//' "$t/app/input-probe.c" | compile -x c -c - -o "$t/wrong.o"
fi
cmp "$t/app/input.$code" "$t/app/checked.$code"
if cmp -s "$t/app/input.$code" "$t/wrong.$code"; then
    echo "Code comparison missed a changed lane" >&2
    exit 1
fi
# Round-trip a reformatted .c input containing tab and CR characters.
sed '2,$s/    /\t/g;2,$s/$/\r/' "$t/app/checked.h" > "$t/spaced.c"
"$bin" build "$t/spaced.c" examples/Buffers.lean "$t/again"
cmp "$t/app/checked.h" "$t/again/checked.h"
cmp "$t/app/checked.$code" "$t/again/checked.$code"

# A mutated parser still proposes a safe, internally consistent kernel.
# Require the source replay itself to detect its missing +1 lane.
sed 's/if (!c->fill) c->src=subscript(p,k);/if (!c->fill) { c->src=subscript(p,k); c->src.lane=0; }/' toolchain/loops.c >"$t/loops.c"
compile -Itoolchain toolchain/checked.c toolchain/frontend.c \
    toolchain/driver.c toolchain/bootstrap.c toolchain/bind.c toolchain/project.c toolchain/machine.c toolchain/proc.c "$t/loops.c" -o "$t/faulty"
if CLEAN_VERIFY_DIR="$LEAN_PATH" "$t/faulty" build examples/buffers.h examples/Buffers.lean "$t/bad" >"$t/log" 2>&1; then
    echo "Accepted a parser that dropped a lane" >&2; exit 1
fi
grep -Fq 'words src' "$t/log" || { head -15 "$t/log"; exit 1; }
test ! -e "$t/bad/Checked.lean"
test ! -e "$t/bad/checked.h"

# Preserve the source tokens but change the exact C output or Lean binding.
reject_certificate() {
    sed "$1" "$t/app/Translation.lean" >"$t/Changed.lean"
    if "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$t/Changed.lean" >"$t/log" 2>&1; then
        echo "Accepted certificate mutation $1" >&2; exit 1
    fi
    grep -Fq "$2" "$t/log" || { head -15 "$t/log"; exit 1; }
}
reject_certificate '/^def emitted /s/static inline/static  inline/' 'render program'
reject_certificate '/^def cl_compact /s/program\[0\]/program[1]/' 'List.map (fun f => (f.name, f.kernel)) program'

echo "Rejected altered loop parser, emitted header and binding"

# Even an extra space in the native header emitter violates the exact
# rendering requirement. The source still agrees with the emitted tokens.
sed 's/static inline void %s(/static  inline void %s(/' toolchain/loops.c >"$t/loops.c"
compile -Itoolchain toolchain/checked.c toolchain/frontend.c \
    toolchain/driver.c toolchain/bootstrap.c toolchain/bind.c toolchain/project.c toolchain/machine.c toolchain/proc.c "$t/loops.c" -o "$t/faulty"
if CLEAN_VERIFY_DIR="$LEAN_PATH" "$t/faulty" build examples/buffers.h examples/Buffers.lean "$t/emitter" >"$t/log" 2>&1; then
    echo "Accepted an incorrect C header emitter" >&2; exit 1
fi
grep -Fq 'render program' "$t/log" || { head -15 "$t/log"; exit 1; }
cmp "$t/app/Definitions.lean" "$t/emitter/Definitions.lean"
test ! -e "$t/emitter/checked.h"
echo 'Rejected altered native buffer emitter'
