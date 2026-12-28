#!/bin/sh
# Exercise the independent interface consumer and the final release proof.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
out=$PWD/build/current
for case_name in install streams audit; do
    "${HOST_CC:-gcc}" -std=c17 -O2 -Wall -Wextra -Werror -Itoolchain \
        "toolchain/tests/$case_name.c" -o "$t/$case_name"
    "$t/$case_name" 2>"$t/$case_name.log" || { cat "$t/$case_name.log"; exit 1; }
done
export LEAN_PATH="$PWD/build/verify:$out"
lean_check() { "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$@"; }
grep -qx '14 checked units and modules' "$out/verified"
grep -q "^'Release.verified' " "$out/release.log"
for name in Scalar Bytes Policy ParseProof EmitProof SelfProof AuditProof StreamProof InstallProof PolicyMachine ProjectProof FrontProof DriverProof HostProof; do
    test -s "$out/$name.olean"
done
if test -e "$out/Scalar/MachineProof.lean"; then
    grep -q "^'Translation.machine_c17' " "$out/Scalar/machine.log"
    grep -q "^'Translation.machine' " "$out/Bytes/machine.log"
    grep -q "^'Release.elf' " "$out/Policy/machine.log"
    grep -q "^'Release.policy' " "$out/Policy/machine.log"
    # Change the allowed index from two to three in the real CMP.
    sed 's/0x48, 0x83, 0xfa, 0x02/0x48, 0x83, 0xfa, 0x03/' \
        "$out/Policy/MachineProof.lean" > "$t/WrongPolicy.lean"
    if lean_check "$t/WrongPolicy.lean" >"$t/log" 2>&1; then
        echo "Wrong machine policy accepted" >&2; exit 1
    fi
    grep -q 'error:' "$t/log"
    grep -q 'decode' "$t/log" || { head "$t/log"; exit 1; }
fi
cmp toolchain/checked.c "$out/Scalar/input.c"
for host in frontend driver loops proc machine bind project bootstrap; do
    cmp "toolchain/$host.c" "$out/native/$host.c"
done
cmp "$out/Bytes/checked.h" "$out/native/bytes.h"
cmp "$out/Policy/checked.h" "$out/native/policy.h"
for header in arena cursor parser streams install audit flow process internal checked; do
    cmp "toolchain/$header.h" "$out/native/$header.h"
done

# Exercise the installed control policies without relying on the context hashes.
lean_check toolchain/tests/HostCases.lean
sed '/^def actualDriver :=/s/:= "/:= " /' "$out/Release.lean" >"$t/WrongHost.lean"
if lean_check "$t/WrongHost.lean" >"$t/log" 2>&1; then
    echo "Unverified staged driver accepted" >&2; exit 1
fi
grep -Fq 'actualDriver =' "$t/log" || { head "$t/log"; exit 1; }

# Keep the theorem name, arity and mention of the right C function, but
# replace the useful fact by reflexivity. The independent consumer must fail.
sed '/^theorem cl_space_spec /,/^$/c\
theorem cl_space_spec (c : UInt64) : cl_space c = cl_space c := rfl
' "$out/Scalar/Scalar.lean" >"$t/Scalar.lean"
lean_check --root="$t" -o "$t/Scalar.olean" "$t/Scalar.lean" >"$t/weak.log"
if LEAN_PATH="$t:$LEAN_PATH" lean_check toolchain/SelfProof.lean >"$t/log" 2>&1; then
    echo "Weak scalar contract was accepted" >&2; exit 1
fi
grep -Fq 'cl_space_spec' "$t/log" || { head "$t/log"; exit 1; }

# Reread of a different final include must fail even with legitimate
# project modules and a completely successful audit of the original.
sed '/^def actualPolicyC :=/s/ < 3ULL/ <= 3ULL/' "$out/Release.lean" >"$t/Changed.lean"
if lean_check "$t/Changed.lean" >"$t/log" 2>&1; then
    echo "Wrong staged header was accepted" >&2; exit 1
fi
grep -Fq 'actualPolicyC' "$t/log" || { head "$t/log"; exit 1; }
sed 's/ < 3ULL/ <= 3ULL/' toolchain/policy.h >"$t/policy.h"
if ./build/clean build "$t/policy.h" toolchain/Policy.lean "$t/rejected" >"$t/log" 2>&1; then
    echo "Accepted an out-of-bounds policy" >&2; exit 1
fi
grep -Fq 'Checked.lean:' "$t/rejected/audit.log" || { head "$t/log"; exit 1; }
test ! -e "$t/rejected/checked.h"

# Compare the native policy with a separate pairwise reference on every
# report of length 0..4 over known and unknown IDs and all initial bitsets.
cat >"$t/test.c" <<'C'
#include <stdint.h>
int main(void) {
    for (unsigned n=0,limit=1;n<=4;n++,limit*=4)
        for (unsigned x=0;x<limit;x++) for (unsigned mask=0;mask<8;mask++) {
            uint64_t ids[4]={0},seen[4]={mask&1,(mask>>1)&1,(mask>>2)&1,42};
            int expected=1;
            for (unsigned i=0;i<n;i++) {
                ids[i]=(x>>(2*i))&3;
                if (ids[i]>=3 || ((mask>>ids[i])&1)) expected=0;
                for (unsigned j=0;j<i;j++) if (ids[i]==ids[j]) expected=0;
            }
            struct cl_state s={n,2,ids,seen};
            cl_policy(&s);
            if (s.cursor || s.ok!=(uint64_t)expected || seen[3]!=42) return 1;
            for (unsigned i=0;i<n;i++) if (ids[i]!=((x>>(2*i))&3)) return 2;
        }
    return 0;
}
C
"${CC:-ftlc}" -std=c17 -O2 -Wall -Wextra -Werror -include build/policy.h "$t/test.c" -o "$t/test"
"$t/test"
echo 'Rejected weakened scalar contract and changed release headers, checked 2728 native policy cases'
