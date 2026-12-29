#!/bin/sh
# A fresh manifest binds the proof and the build to the same inputs.
set -eu
if test -L build/release; then unlink build/release; fi
stage=$(mktemp -d build/proof.XXXXXXXX)
case "$1" in
    audited)
        if test -L build/audited; then unlink build/audited; fi
        sed -n '/^static void lengthFunc(/,/^}/p' build/sqlite-amalgamation-3550000/sqlite3.c > "$stage/original.c"
        cp src/*.c src/*.h proof/*.lean ../../toolchain/simd/Simd.lean ../../toolchain/simd/Masked.lean "$stage/"
        (cd "$stage" && ../tune --emit)
        ;;
    release)
        cp build/audited/source/*.c build/audited/source/*.h build/audited/source/*.lean "$stage/"
        cp build/winner.txt build/function.inc "$stage/"
        sed -n '1,2p' build/selected.h > "$stage/switches.inc"
        sed -n '1p' "$stage/kernel.h" > "$stage/intro.inc"
        sed -n '4,$p' "$stage/kernel.h" > "$stage/loop.inc"
        sed -n '2p' build/audited/Tail/checked.c > "$stage/step.inc"
        sed -n '3p' build/audited/Tail/checked.c > "$stage/skip.inc"
        ;;
    *) exit 2 ;;
esac
(
    cd "$stage"
    sha256sum * > inputs.sha256
    digest=$(sha256sum inputs.sha256)
    printf 'manifest %s inputs.sha256\n' "${digest%% *}" > run.clean
)
cat length.clean project.clean >> "$stage/run.clean"
if [ "$1" = release ]; then cat delivery.clean >> "$stage/run.clean"; fi
"$CLEAN" verify "$stage/run.clean" "$stage/checked"
test -f "$stage/checked/verified"
cmp "$stage/checked/source/tail.c" "$stage/checked/Tail/input.c"
if [ "$1" = release ]; then cmp "$stage/checked/source/function.inc" build/function.inc; fi
ln -sfn "${stage#build/}/checked" "build/$1"
