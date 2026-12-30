/* One binary per proposal. The evaluator supplies bytes over stdin.
   No workload name, generator seed or phase reaches the timed function. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "kernel.h"
#include "oracle.h"

static size_t cases;

static void check(const uint8_t *p,size_t n,uint64_t *expected) {
    uint64_t actual[OUTPUTS];
    memset(actual,0xa5,sizeof actual);
    oracle(p,n,expected);
    scan(p,n,actual);
    for (unsigned i=0;i<OUTPUTS;++i) {
        if (actual[i]==expected[i]) continue;
        fprintf(stderr,"case %zu length %zu output %u expected %llu got %llu\n",
                cases,n,i,(unsigned long long)expected[i],(unsigned long long)actual[i]);
        exit(1);
    }
    ++cases;
}

static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW,&ts)) abort();
    return (uint64_t)ts.tv_sec*1000000000u+ts.tv_nsec;
}

static void differential(void) {
    uint64_t want[OUTPUTS];
    uint32_t state=1;
    for (size_t i=0;i<900;++i) {
        size_t n=i<194 ? i : 1+(state%8192);
        uint8_t *p=malloc(n ? n : 1);
        if (!p) abort();
        for (size_t j=0;j<n;++j) {
            state=1664525u*state+1013904223u;
            p[j]=(uint8_t)(state>>24);
        }
        check(p,n,want);
        for (int j=0;j<256 && i<194;++j) {
            memset(p,j,n);
            check(p,n,want);
            if (n) p[(i*31+j)%n]^=255;
            check(p,n,want);
        }
        free(p);
    }
    printf("%zu independent differential cases\n",cases);
}

int main(int argc,char **argv) {
    if (argc==1) { differential(); return 0; }
    if (argc!=2) return 2;
    size_t n=strtoull(argv[1],NULL,10);
    if (!n || n>(1u<<26)) return 2;
    uint8_t *p=malloc(n);
    if (!p || fread(p,1,n,stdin)!=n || getchar()!=EOF) return 2;
    uint64_t want[OUTPUTS], result[OUTPUTS]={0};
    check(p,n,want);
    void (*volatile call)(const uint8_t *,size_t,uint64_t *)=scan;
    size_t rounds=1+8388608/(n+64);
    uint64_t start=now();
    for (size_t i=0;i<rounds;++i) call(p,n,result);
    uint64_t elapsed=now()-start;
    if (memcmp(result,want,sizeof want) || !elapsed) return 1;
    printf("%llu ",(unsigned long long)elapsed);
    for (size_t i=0;i<OUTPUTS;++i) printf("%016llx",(unsigned long long)result[i]);
    putchar('\n');
    free(p);
    return 0;
}
