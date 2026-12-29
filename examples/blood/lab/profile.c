/* Single-worker diagnostic only. The instrumented tree.h is a temporary
   copy. Times include descheduling and clock overhead, so do not compare
   this executable against a release. Subtract nested formatting from scan. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

enum phase { OPEN, OPENAT, READ, CLOSE, DENTS, SCAN, FORMAT, TRANSFER, PHASES };
static uint64_t calls[PHASES], elapsed[PHASES], accounted, bytes_read;

static uint64_t stamp(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

#define MEASURE(phase,fn,...) __extension__ ({                         \
    uint64_t prior=accounted, start=stamp();                           \
    __auto_type result=fn(__VA_ARGS__);                               \
    int saved=errno;                                                  \
    uint64_t duration=stamp()-start-(accounted-prior);                 \
    accounted+=duration;                                              \
    elapsed[phase]+=duration;                                         \
    ++calls[phase];                                                   \
    if ((phase)==READ && result>0) bytes_read+=(uint64_t)result;      \
    errno=saved;                                                      \
    result;                                                           \
})
#include "profile-tree.h"

int main(int argc,char **argv) {
    if (argc!=7 || strcmp(argv[3],"-j1") ||
        (strcmp(argv[4],"-n") && strcmp(argv[4],"-c"))) return 2;
    uint64_t start=stamp();
    int rc=tree_search(argc-2,argv+2);
    uint64_t total=stamp()-start;
    if (rc || accounted>total || !bytes_read || !calls[OPEN] ||
        !calls[OPENAT] || !calls[READ] || !calls[CLOSE] || !calls[DENTS] ||
        !calls[SCAN] || !calls[FORMAT] || !calls[TRANSFER]) return 1;
    fprintf(stderr,"%s,%s,%" PRIu64 ",%" PRIu64,argv[1],argv[2],bytes_read,total);
    for (int i=0;i<PHASES;++i)
        fprintf(stderr,",%" PRIu64 ",%" PRIu64,calls[i],elapsed[i]);
    fprintf(stderr,",%" PRIu64 "\n",total-accounted);
    return fflush(stderr) || ferror(stderr);
}
