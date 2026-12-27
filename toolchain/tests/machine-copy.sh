#!/bin/sh
# The outlined name-copy loop must work at every allowed length.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
export REAL="${HOST_CC:-gcc}"
"$bin" machine --copy toolchain/bytes.h toolchain/Bytes.lean "$t/good"
cmp "$t/good/input-copy.o" "$t/good/copy.o"
grep -q "'Translation.machine'" "$t/good/machine.log"
test -s "$t/good/MachineProof.lean"
cat >"$t/run.c" <<'C'
void cl_copy_name(unsigned char *restrict, const unsigned char *restrict, unsigned);
int main(void) {
    unsigned char src[96], dst[98];
    for (unsigned i=0; i<96; ++i) src[i]=(unsigned char)(i+1);
    for (unsigned n=0; n<=96; ++n) {
        for (unsigned i=0; i<98; ++i) dst[i]=0;
        cl_copy_name(dst+1,src,n);
        for (unsigned i=0; i<98; ++i)
            if (dst[i]!=(i<=n ? i : 0)) return 1;
        for (unsigned i=0; i<96; ++i) if (src[i]!=i+1) return 1;
    }
    return 0;
}
C
"$REAL" -std=c17 -O2 "$t/run.c" "$t/good/copy.o" -o "$t/run"
"$t/run"

# Give both builds the same wrong loop. Each mutation must fail at the
# proof step, even though the normal object equality check succeeds.
export FAKE="$t/wrong.o"
cat >"$t/backend" <<'WRAPPER'
#!/bin/sh
set -eu
for arg in "$@"; do
    case "$arg" in
        */copy.o|*/input-copy.o) cp "$FAKE" "$arg"; exit ;;
    esac
done
exec "$REAL" "$@"
WRAPPER
chmod +x "$t/backend"
reject() {
    as --64 -o "$FAKE" <<ASM
.text
.globl cl_copy_name
.type cl_copy_name,@function
cl_copy_name:
    testl %edx,%edx
    je .Lend
    movl %edx,%edx
    xorl %eax,%eax
.Lloop:
    movzbl (%rsi,%rax),%ecx
    movb %cl,($2,%rax)
    addq \$$3,%rax
    cmpq %rdx,%rax
    jne $4
.Lend:
    ret
.size cl_copy_name,.-cl_copy_name
ASM
    if HOST_CC="$t/backend" "$bin" machine --copy toolchain/bytes.h toolchain/Bytes.lean \
        "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted wrong copy loop at $1" >&2; exit 1
    fi
    cmp "$t/$1/input-copy.o" "$t/$1/copy.o"
    grep -Fq 'Candidate.lean:' "$t/log" || { head -20 "$t/log"; exit 1; }
    test ! -e "$t/$1/MachineProof.lean"
}
reject stride %rdi 2 .Lloop
reject destination %rsi 1 .Lloop
reject branch %rdi 1 .Lend
echo 'Rejected altered copy stride, destination and branch target'
