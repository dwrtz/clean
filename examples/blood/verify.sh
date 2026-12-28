#!/bin/sh
# Build from the same files CLean captured, including the native wrappers.
set -eu
dir=$(mktemp -d build/verify.XXXXXXXX)
sha256sum *.lean query.c search.c cgrep.c cjq.c tree.h > build/inputs.sha256
digest=$(sha256sum build/inputs.sha256)
printf 'manifest %s build/inputs.sha256\n' "${digest%% *}" > "$dir/run.clean"
cat project.clean >> "$dir/run.clean"
# Project paths are relative to the recipe. Stage every input in the fresh directory.
mkdir "$dir/build"
cp build/inputs.sha256 "$dir/build/"
cp *.lean query.c search.c cgrep.c cjq.c tree.h "$dir/"
"${CLEAN:-../../build/clean}" verify "$dir/run.clean" "$dir/out"
test -f "$dir/out/verified"
cmp "$dir/out/Search/input.c" "$dir/out/source/search.c"
cmp "$dir/out/Query/input.c" "$dir/out/source/query.c"
ln -sfn "${dir#build/}/out" build/verified
