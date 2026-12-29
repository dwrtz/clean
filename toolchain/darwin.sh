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
# Check the seed's exact parser headers and retain the same independent
# comparison input used by parser-mutations.sh after a Linux bootstrap.
CLEAN_VERIFY_DIR="$LEAN_PATH" "$stage/seed" parser toolchain/cursor.h toolchain/parser.h "$stage/parser"
cmp toolchain/cursor.h "$stage/parser/cursor.h"
cmp toolchain/parser.h "$stage/parser/parser.h"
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
ln -sfn "$(basename "$stage")/parser/ParserCertificate.lean" build/ParserCertificate.lean
mv "$stage/clean" build/clean
