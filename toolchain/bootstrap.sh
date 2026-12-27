#!/bin/sh
# The seed compiler is trusted only for the first build. Stage 1 and stage 2
# compile the same inputs using their own scanner and checked word functions.
set -eu
mkdir -p build
work=$(mktemp -d build/bootstrap.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cc=${CC:-cc}
LEAN=${LEAN:-lean}

# Rebuild every proof module, including the grammar and both emitter proofs.
# The seed cannot supply cached checker modules. Stage 1 and 2 use the
# same independently built Lean validator over their own output bytes.
CLEAN_VERIFY_DIR="$work/verify"
export CLEAN_VERIFY_DIR
mkdir "$CLEAN_VERIFY_DIR"
for unit in Syntax Lex Parse Program Emit Well Validate; do
    LEAN_PATH="$CLEAN_VERIFY_DIR" "$LEAN" --root=toolchain/verify -j2 -DwarningAsError=true \
        -o "$CLEAN_VERIFY_DIR/$unit.olean" "toolchain/verify/$unit.lean"
done
cp toolchain/verify/Main.lean "$CLEAN_VERIFY_DIR/"
set -- toolchain/frontend.c toolchain/driver.c toolchain/map.c toolchain/audio.c
"$cc" -std=c17 -O2 -g0 -Wall -Wextra -Werror -include toolchain/checked.h \
    -c toolchain/checked.c -o "$work/seed.o"
"$cc" -std=c17 -O2 -g0 -Wall -Wextra -Werror "$work/seed.o" "$@" -o "$work/seed"
for stage in first second; do
    if [ "$stage" = first ]; then driver="$work/seed"; else driver="$work/first/clean"; fi
    "$driver" build toolchain/checked.c toolchain/Contracts.lean "$work/$stage" "$@"
    "$cc" -std=c17 -Wall -Wextra -Werror -include toolchain/checked.h \
        -fsyntax-only "$work/$stage/checked.c"
done
for file in input.c parse.trace obligations.txt checked.c Definitions.lean Translation.lean \
            translation.log Checked.lean audit.log checked.o clean; do
    cmp "$work/first/$file" "$work/second/$file"
done
mkdir -p build/verify
cp "$CLEAN_VERIFY_DIR"/* build/verify/
cp "$work/second/input.c" "$work/second/Definitions.lean" "$work/second/obligations.txt" build/
cp "$work/second/Translation.lean" "$work/second/translation.log" "$work/second/parse.trace" build/
cp "$work/second/Checked.lean" "$work/second/checked.c" "$work/second/audit.log" build/
mv "$work/second/clean" build/clean
echo "Bootstrap passed. Successive generated C, Lean, audits, objects and executables agree."
