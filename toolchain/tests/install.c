#include <assert.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int ops, target, current, linked;
static jmp_buf rejected;
static int change(const char *from,const char *to) {
    if (!strcmp(from,"second") && !strcmp(to,"target")) {
        assert(!target);
        if (!(ops&1)) return -1;
        target=1;
    } else if (!strcmp(from,"next") && !strcmp(to,"build/current")) {
        assert(target);
        if (!(ops&2)) return -1;
        current=1;
    } else {
        assert(!strcmp(from,"target") && !strcmp(to,"second"));
        assert(target && !current);
        if (!(ops&4)) return -1;
        target=0;
    }
    return 0;
}
static _Noreturn void reject(const char *unused) {
    (void)unused;
    longjmp(rejected,1);
}
static void alias(const char *name,const char *dest) {
    assert(current && target && !strcmp(name,"build/clean") && !strcmp(dest,"current/clean"));
    if (!(ops&8) && !linked) reject("failed");
    linked=1;
}
#define rename change
#include "install.h"
#undef rename
int main(void) {
    for (ops=0;ops<32;++ops) {
        target=current=0;
        linked=!!(ops&16);
        if (!setjmp(rejected)) {
            install("second","target","next");
            assert((ops&3)==3 && (ops&24));
            assert(current && target && linked);
        } else {
            assert((ops&3)!=3 || !(ops&24));
            assert(linked==!!(ops&16));
            assert(current==((ops&3)==3));
            assert(target==((ops&1) && (current || !(ops&4))));
        }
    }
    puts("All 32 operation and alias cases passed");
    return 0;
}
