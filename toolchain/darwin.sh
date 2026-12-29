#!/bin/sh
# macOS has no /proc/self/exe. Install the C seed with freshly compiled
# checker modules, without claiming a self-hosted Linux release.
set -eu
stage=$(mktemp -d build/darwin.XXXXXXXX)
cp build/seed "$stage/seed"
mkdir "$stage/verify"
export LEAN_PATH="$PWD/$stage/verify"
# The bootstrap owns the dependency order.
sed -n '/const modules\[\]={/,/^};/p' toolchain/bootstrap.c |
    grep -o '"[A-Za-z0-9]*"' | tr -d '"' >"$stage/modules"
grep -qx FlowCheck "$stage/modules"
while read -r m; do
    "${LEAN:-lean}" --root=toolchain/verify -j2 -s65536 -DwarningAsError=true \
        -o "$stage/verify/$m.olean" "toolchain/verify/$m.lean"
done <"$stage/modules"
cat >"$stage/clean" <<SCRIPT
#!/bin/sh
set -eu
root=\$(cd "\$(dirname "\$0")/$(basename "$stage")" && pwd)
export CLEAN_VERIFY_DIR="\$root/verify"
export CC="\${CC:-clang}"
exec "\$root/seed" "\$@"
SCRIPT
chmod +x "$stage/clean"
# Standalone Lean regression tests use the conventional build/verify path.
ln -sfn "$(basename "$stage")/verify" build/verify
mv "$stage/clean" build/clean
