#!/bin/sh
# Test the independent Lean ELF verifier, bypassing machine.c after capture.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export CLEAN_VERIFY_DIR="$PWD/build/verify"
export LEAN_PATH="$CLEAN_VERIFY_DIR"
echo 'int main(void) { return 0; }' > "$t/host.c"
./build/clean machine --unit examples/machine/difference.c examples/machine/Difference.lean \
    "$t/core" "$t/host.c"
grep -q "^'Translation.elf' does not depend on any axioms" "$t/core/machine.log"
cp "$t/core/clean" "$t/candidate"
cp "$t/core/checked.o" "$t/checked.o"
{
    echo 'import MachineUnit'
    echo 'import Elf'
    sed -n '/^def symbol/p; /^def elfSymbols /,/^theorem elf :/p' "$t/core/MachineProof.lean"
    cat <<'LEAN'
open CLean.Elf
example : elfObject.Recorded (symbol0.name, symbol0.bytes) :=
  Image.recorded elf.1 _ (by simp [elfSymbols, symbols])
example : elfObject.file.slice elfObject.start (code elfSymbols).length =
    elfLinked.file.slice elfLinked.start (code elfSymbols).length :=
  Image.linked_bytes elf.1 elf.2

-- Keep all bytes unchanged and lie about the label, length, section or offset.
example : elfObject.check false [("cl_other",symbol0.bytes)] = false := by decide +kernel
example : elfObject.check false [(symbol0.name,symbol0.bytes.tail)] = false := by decide +kernel
example : ({elfObject with text := elfObject.symtab}).check false elfSymbols = false := by decide +kernel
def shifted := {elfLinked with displacement := elfLinked.displacement + 1}
example : shifted.check true elfSymbols = false := by decide +kernel

-- Keep the claim unchanged and corrupt exactly one bit of a real ELF.
def flipByte (img : Image) (pos : Nat) : Image :=
  let index := pos / 512
  let tree := img.file.pages
  let word := tree.get index ^^^ 2^(8*(pos%512))
  let pages := Pages.split index tree (.split (index+1) (.page word) tree)
  {img with file := {img.file with pages := pages}}
def alteredAddress := flipByte elfLinked ((elfLinked.entries symbol0.name).headD 0 + 8)
def alteredCode := flipByte elfLinked elfLinked.start
def alteredSection := flipByte elfObject (elfObject.sh elfObject.text + 24)
def alteredMapping := flipByte elfLinked 32
example : alteredAddress.check true elfSymbols = false := by decide +kernel
example : alteredCode.check true elfSymbols = false := by decide +kernel
example : alteredSection.check false elfSymbols = false := by decide +kernel
example : alteredMapping.check true elfSymbols = false := by decide +kernel
LEAN
} > "$t/Candidate.lean"
check() { "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$t/Candidate.lean"; }
check
# Change the actual file after capture. The theorem over the embedded ELF
# still holds, so rejection here must come from Lean's separate disk read.
printf '\000' | dd of="$t/candidate" bs=1 conv=notrunc 2>/dev/null
if check > "$t/stale" 2>&1; then
    echo 'Accepted stale ELF evidence' >&2; exit 1
fi
grep -q 'ELF page 0 differs' "$t/stale"
echo 'Rejected changed ELF labels, lengths, sections, offsets, code, mapping and stale file'
