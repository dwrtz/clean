/* Independent project layout and oracle. Only compute() is timed. */
#include <fenv.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include "kernel.h"

typedef struct { size_t a, b; } Lengths;
#include "shape.h"
#if FLOATING
typedef float Input;
typedef float Answer;
#else
typedef uint8_t Input;
typedef uint32_t Answer;
#endif
#include "oracle.h"

_Static_assert(RANK <= 6 && FREE >= 1 && FREE < RANK, "test shape");
_Static_assert(sizeof(Answer)==4 && sizeof(size_t)==8, "target ABI");

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}

static uint32_t seed = 100;
static uint32_t draw(void) {
    seed = seed*1664525u+1013904223u;
    return seed;
}

static void fill(Input *v, size_t n, const uint8_t *src, unsigned kind) {
    for (size_t i=0; i<n; ++i) {
#if FLOATING
        uint32_t x;
        if (src) memcpy(&x,src+4*i,4);
        else x = draw();
        /* Finite, both signs, include subnormals and exact halfway cases. */
        uint32_t exponent = ((x>>23)&255)%166;
        x = (x & UINT32_C(0x807fffff)) | (exponent<<23);
        static const uint32_t edge[] = {0,0x80000000,1,0x80000001,0x007fffff,
            0x00800000,0x3f800000,0xbf800000,0x33800000,0x3f800001,
            0x40000000,0xbf800001,0x4b000000,0xcb000000};
        if (kind==1) x = edge[i%(sizeof edge/sizeof *edge)];
        if (kind==2) x = (i&1) ? 0xbf800000 : 0x3f800000;
        memcpy(v+i,&x,4);
#else
        uint8_t x = src ? src[i] : (uint8_t)(draw()>>24);
        v[i] = kind==1 ? 255 : kind==2 ? (i&1 ? 255 : 0) : x;
#endif
    }
}

static void trial(const size_t *d, size_t padding, unsigned kind,
                  const uint8_t *data, size_t length) {
    size_t s[2*RANK] = {0};
    Lengths n = layout(d,s,padding);
    size_t cells=1, terms=1;
    for (size_t i=0; i<FREE; ++i) cells *= d[i];
    for (size_t i=FREE; i<RANK; ++i) terms *= d[i];
    if (terms>65536 || cells>(1u<<25) || n.a>(1u<<26) || n.b>(1u<<26)) abort();
    if (data && (!terms || !cells || length!=(n.a+n.b)*sizeof(Input))) abort();
    Input *a = malloc(n.a ? n.a*sizeof(Input) : 1);
    Input *b = malloc(n.b ? n.b*sizeof(Input) : 1);
    size_t bytes = cells*sizeof(Answer);
    Answer *out = malloc(bytes ? bytes : 1), *want = malloc(bytes ? bytes : 1);
    if (!a || !b || !out || !want) abort();
    fill(a,n.a,data,kind);
    fill(b,n.b,data ? data+n.a*sizeof(Input) : NULL,kind);
    memset(out,0xa5,bytes);
    oracle(d,s,a,b,want);
    compute(d,s,a,b,out);
    if (memcmp(want,out,bytes)) {
        fprintf(stderr,"wrong output at dimensions");
        for (size_t i=0; i<RANK; ++i) fprintf(stderr," %zu",d[i]);
        fprintf(stderr," padding %zu case %u\n",padding,kind);
        abort();
    }
    if (data) {
        void (*volatile call)(const size_t *, const size_t *, const Input *,
                              const Input *, Answer *) = compute;
        uint64_t rounds = 1+4194304/(cells*terms);
        uint64_t t = now();
        for (uint64_t i=0; i<rounds; ++i) call(d,s,a,b,out);
        uint64_t elapsed = now()-t;
        if (!elapsed || memcmp(want,out,bytes)) abort();
        uint64_t sum = 0;
        for (size_t i=0; i<bytes; ++i) sum = 257*sum+((uint8_t*)out)[i];
        printf("%llu %llu\n",(unsigned long long)elapsed,(unsigned long long)sum);
    }
    free(out); free(want); free(a); free(b);
}

int main(int argc, char **argv) {
#if FLOATING
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fegetround()!=FE_TONEAREST || (fpcr & ((1u<<24)|3u))) return 3;
#endif
    size_t d[RANK];
    if (argc==1) {
        size_t cases=0;
        for (size_t i=0; i<RANK; ++i) d[i]=1;
        for (size_t i=0; i<RANK; ++i) {
            d[i]=0; trial(d,0,0,NULL,0); d[i]=1; ++cases;
        }
        d[RANK-1]=65536;
        trial(d,0,1,NULL,0); ++cases;
        static const size_t edge[] = {0,1,2,3,4,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129};
        for (size_t j=0; j<800; ++j,++cases) {
            for (size_t i=0; i<RANK; ++i) d[i]=1+((draw()>>24)%3);
            size_t w=sizeof edge/sizeof *edge;
            d[FREE-1] = j<w*w ? edge[j%w] : (draw()>>24)%137;
            d[RANK-1] = j<w*w ? edge[j/w] : (draw()>>24)%49;
            trial(d,j%5,j<400 ? j%3 : 0,NULL,0);
        }
        printf("%zu independent differential cases\n",cases);
        return 0;
    }
    if (argc!=2) return 1;
    size_t n = strtoull(argv[1],NULL,10);
    if (n<=2*RANK || n>(1u<<26)) return 1;
    uint8_t *raw = malloc(n);
    if (!raw || fread(raw,1,n,stdin)!=n || getchar()!=EOF) return 1;
    for (size_t i=0; i<RANK; ++i) {
        d[i] = raw[2*i]+256u*raw[2*i+1];
        if (!d[i] || d[i]>512) return 1;
    }
    trial(d,0,0,raw+2*RANK,n-2*RANK);
    free(raw);
    return 0;
}
