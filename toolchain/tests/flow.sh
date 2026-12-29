#!/bin/sh
# Check the public projection, the independent reader and the order proof.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=${CLEAN:-./build/clean}
cp examples/flow/* "$t/"
"${HOST_CC:-gcc}" -std=c17 -Wall -Wextra -Werror -fsyntax-only "$t/pipeline.c"
"$bin" verify "$t/project.clean" "$t/good"
grep -q "^'Pipeline.ordered' " "$t/good/Pipeline.log"

mutate() {
    sed "$2" examples/flow/pipeline.c > "$t/pipeline.c"
    if "$bin" verify "$t/project.clean" "$t/$1" > "$t/log" 2>&1; then
        echo "Accepted $1" >&2
        exit 1
    fi
    test ! -e "$t/$1/verified"
    grep -Fq "$3" "$t/log" || { head "$t/log"; exit 1; }
}
# Neither a conditional call nor a loop body can establish a prerequisite
# on every path. A string or comment cannot compensate for an omitted call.
mutate conditional '1,/^        compare();/s/^        compare();/        if (error) compare();/' 'error:'
mutate loop '1,/^        compare();/s/^        compare();/        while (count--) compare();/' 'error:'
mutate comment '1,/^        compare();/s@^        compare();@        (void)"compare();"; /* compare(); */@' 'error:'
mutate shortcircuit '1,/^        compare();/s/^        compare();/        (void)(error \&\& (compare(),1));/' 'error:'
mutate early 's/^    publish();/    if (error) return; publish();/' 'error:'
mutate jump 's/^    publish();/    goto escape; escape: publish();/' 'flow: unsupported transfer'
mutate nesting 's/^    publish();/    publish(];/' 'flow: unmatched delimiter'

# Keep the source literal intact and tamper with a proposed call in the tree.
sed 's/\.call "publish"/.call "log_status"/' "$t/good/Pipeline.lean" > "$t/Tamper.lean"
if LEAN_PATH="${CLEAN_VERIFY_DIR:-$PWD/build/verify}" "${LEAN:-lean}" -j2 -s65536 \
    -DwarningAsError=true "$t/Tamper.lean" > "$t/log" 2>&1; then
    echo 'Accepted altered call tree' >&2; exit 1
fi
grep -q 'flow replay: wrong control tree' "$t/log" || { head "$t/log"; exit 1; }
echo 'Flow rejected unsafe control paths and mismatched C evidence'

# The native scanner rejects the 97th opener and the 65,537th token
# before it writes a slot. Both failures precede Lean elaboration.
for limit in delimiter token; do
    if test "$limit" = delimiter; then
        printf '%97s' '' | tr ' ' '(' > "$t/pipeline.c"
    else
        printf '%65537s' '' | tr ' ' ';' > "$t/pipeline.c"
    fi
    if "$bin" verify "$t/project.clean" "$t/$limit" >"$t/log" 2>&1; then
        echo "Accepted $limit overflow" >&2; exit 1
    fi
    grep -Fq "flow: $limit" "$t/log" || { head "$t/log"; exit 1; }
    test ! -e "$t/$limit/verified"
done

# Check the reader's own table guards separately from the projected policy.
cp toolchain/flow.h toolchain/tests/FlowBounds.* "$t/"
cat >"$t/slots.clean" <<'EOF'
module Table.lean
bind FlowBounds.clean
append FlowBounds.lean
require Scan capacity invariant peer
audit
EOF
"$bin" verify "$t/slots.clean" "$t/safe"
sed 's/depth>=FLOW_DEPTH) reject("flow: delimiter/depth>FLOW_DEPTH) reject("flow: delimiter/' toolchain/flow.h >"$t/flow.h"
if "$bin" verify "$t/slots.clean" "$t/overflow" >"$t/log" 2>&1; then
    echo 'Accepted delimiter stack overflow' >&2; exit 1
fi
grep -q 'Table.lean:.*error:' "$t/log" || { head "$t/log"; exit 1; }
test ! -e "$t/overflow/verified"
echo 'Checked token storage and rejected a delimiter stack overflow'
