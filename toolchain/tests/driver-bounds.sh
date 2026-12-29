#!/bin/sh
# Check byte limits in the native reader and the contracts on the driver
# and bootstrap expressions independently of their context digests.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
clean=${CLEAN:-./build/clean}
cp toolchain/Driver.clean toolchain/Bootstrap.clean \
    toolchain/driver.c toolchain/bootstrap.c toolchain/process.h \
    toolchain/internal.h toolchain/checked.h "$t/"

# Exercise the same helper as the driver and binder. Simulate interruptions,
# errors and unexpected PIDs. Obtain normal statuses from real children.
cat > "$t/wait.c" <<'C'
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

enum { REAL, ERROR, EMPTY, OTHER, SIGNAL };
static int mode,calls;
static pid_t reply(pid_t child,int *status,int options) {
    if (child<=0 || options || ++calls>4) abort();
    if (calls<=3) {
        errno=EINTR;
        return -1;
    }
    if (mode==ERROR) {
        errno=ECHILD;
        return -1;
    }
    if (mode==EMPTY) return 0;
    if (mode==OTHER) return child+1;
    if (mode==SIGNAL) {
        *status=15; /* Linux wait status for termination by SIGTERM. */
        return child;
    }
    return waitpid(child,status,options);
}
#define waitpid reply
#include "process.h"
#undef waitpid

static void check(pid_t child,int expected) {
    calls=0;
    int ok=123;
    wait_success(child,&ok);
    if (ok!=expected || calls!=(child>0 ? 4 : 0)) abort();
}
int main(void) {
    check(-1,0);
    check(0,0);
    for (mode=ERROR;mode<=SIGNAL;++mode) check(7,0);
    mode=REAL;
    for (int code=0;code<2;++code) {
        pid_t child=fork();
        if (child<0) abort();
        if (!child) _exit(code);
        check(child,code==0);
    }
    return 0;
}
C
"${HOST_CC:-gcc}" -std=c17 -O2 -Wall -Wextra -Werror "$t/wait.c" -o "$t/wait"
"$t/wait"

# Pad a valid binding manifest with a comment up to the final legal byte.
size=$(wc -c < "$t/Driver.clean")
cp "$t/Driver.clean" "$t/Padded.clean"
printf '#%*s' "$((4194304-size-1))" '' >> "$t/Padded.clean"
"$clean" bind "$t" Padded.clean "$t/Padded.lean"
printf x >> "$t/Padded.clean"
if "$clean" bind "$t" Padded.clean "$t/Big.lean" >"$t/log" 2>&1 ||
   ! grep -q 'unsupported input size' "$t/log"; then
    cat "$t/log" >&2
    echo "Expected a rejection above 4 MiB" >&2
    exit 1
fi

check() {
    rm -f "$t/Driver.lean" "$t/Bootstrap.lean"
    "$clean" bind "$t" Driver.clean "$t/Driver.lean" || return 1
    "$clean" bind "$t" Bootstrap.clean "$t/Bootstrap.lean" || return 1
    {
        printf 'def processSource := r#"'
        cat "$t/process.h"
        printf '"#\n'
        cat "$t/Driver.lean" "$t/Bootstrap.lean" toolchain/DriverProof.lean
    } > "$t/Check.lean"
    "${LEAN:-lean}" -j2 -DwarningAsError=true "$t/Check.lean"
}
check
cmp "$t/Driver.lean" "$t/Padded.lean"
mutate() {
    sed "$2" "toolchain/$1.c" > "$t/$1.c"
    if check > "$t/log" 2>&1 || ! grep -q 'Check.lean:.*error:' "$t/log"; then
        cat "$t/log" >&2
        echo "Expected a Lean failure after $1 mutation" >&2
        exit 1
    fi
    cp "toolchain/$1.c" "$t/"
}
mutate driver 's/capacity=bytes+1/capacity=bytes/'
mutate driver 's/path_count>=32/path_count>32/'
mutate driver 's/hosts>64/hosts>90/'
mutate bootstrap 's/count>capacity-4/count>capacity-3/'
sed 's/WEXITSTATUS(status)==0/WEXITSTATUS(status)!=0/' toolchain/process.h >"$t/process.h"
if check > "$t/log" 2>&1 || ! grep -q 'Check.lean:.*error:' "$t/log"; then
    cat "$t/log" >&2
    echo "Expected rejection of reversed child status" >&2
    exit 1
fi
echo "Checked child status, allocation, destination and argument bounds"
