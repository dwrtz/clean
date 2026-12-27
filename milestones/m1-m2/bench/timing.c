#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t kernel(const uint8_t *, const uint8_t *, uint32_t);
extern kernel sad_scalar, sad_avx2;
static kernel *const arms[] = {sad_scalar, sad_avx2};
static volatile uint64_t sink;

enum { MIB = 1024*1024, WARM = 5, BLOCKS = 30 };
typedef struct { const uint8_t *a, *b; uint32_t n; } Job;
typedef struct {
    const char *name;
    unsigned count;
    uint32_t fixed;
    Job *jobs;
    uint8_t **storage;
    uint64_t expected;
    unsigned rounds[2], first[BLOCKS];
} Bank;

#define SET(tag, jobsN, size) { .name = tag, .count = jobsN, .fixed = size }
static Bank banks[] = {
    SET("tiny",320,0), SET("short",960,0), SET("block",60,0),
    SET("large",60,0), SET("stream",0,MIB),
    SET("n31",1,31), SET("n32",1,32), SET("n33",1,33),
    SET("n4096",1,4096), SET("n65536",1,65536), SET("n262144",1,262144),
    SET("n1048576",1,MIB)
};
enum { NB = sizeof banks / sizeof banks[0] };
static uint32_t state;
static uint32_t random32(void) {
    state ^= state << 13; state ^= state >> 17; state ^= state << 5;
    return state;
}
static void shuffle(unsigned *v, unsigned n) {
    while (n>1) {
        unsigned j = random32()%n, t = v[--n];
        v[n] = v[j]; v[j] = t;
    }
}
static uint32_t length(unsigned t, unsigned index) {
    static const unsigned block[] = {4095,4096,4097,16384};
    static const unsigned large[] = {65536,262144,MIB};
    switch (t) {
        case 0: return index%64;
        case 1: return 64+index;
        case 2: return block[index%4];
        case 3: return large[index%3];
        default: return banks[t].fixed;
    }
}
static uint8_t *allocate(size_t n) {
    uint8_t *p = aligned_alloc(64,(n+63)&~(size_t)63);
    if (!p) { perror("aligned_alloc"); exit(2); }
    return p;
}
static void prepare(unsigned t) {
    Bank *b = banks+t;
    unsigned n = b->count;
    b->jobs = calloc(n,sizeof(Job));
    b->storage = calloc(2*n,sizeof(uint8_t *));
    if (!b->jobs || !b->storage) abort();
    unsigned idx[n], kinds[n], patterns[n];
    for (unsigned j=0; j<n; ++j) {
        idx[j] = j; kinds[j] = j%20; patterns[j] = j%3;
    }
    shuffle(idx,n); shuffle(kinds,n); shuffle(patterns,n);
    for (unsigned j=0; j<n; ++j) {
        uint32_t size = length(t,idx[j]);
        unsigned k = t<4 ? kinds[j] : 0;
        unsigned pattern = t<5 ? patterns[j] : 0;
        uint8_t *x = allocate(size+128), *y = k<18 ? allocate(size+128) : NULL;
        b->storage[2*j] = x; b->storage[2*j+1] = y;
        if (k>=10 && k<18) { x += random32()%64; y += random32()%64; }
        /* Realizable aliases. Identical and +1 views share one random backing array. */
        if (k>=18) { y = x + (k-18); pattern = 0; }
        if (pattern==0) {
            for (unsigned i=0; i<=size; ++i) x[i] = (uint8_t)random32();
            if (k<18) for (unsigned i=0; i<size; ++i) y[i] = (uint8_t)random32();
        } else {
            memset(x,0,size); memset(y,pattern==1 ? 0 : 255,size);
        }
        b->jobs[j] = (Job){x,y,size};
        uint64_t ref = 0;
        for (unsigned i=0; i<size; ++i) {
            uint64_t u=x[i],v=y[i];
            ref += u+v-2*(u<v?u:v);
        }
        for (unsigned a=0; a<2; ++a) {
            if (arms[a](x,y,size)!=ref) {
                fprintf(stderr,"oracle mismatch: %s job %u arm %u\n", b->name,j,a);
                exit(3);
            }
        }
        b->expected += ref;
    }
}
static void cleanup(void) {
    for (unsigned t=0; t<NB; ++t) {
        Bank *b=banks+t;
        if (b->storage)
            for (unsigned j=0; j<2*b->count; ++j) free(b->storage[j]);
        free(b->storage); free(b->jobs);
    }
}
static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW,&ts)) { perror("clock"); exit(4); }
    return (uint64_t)ts.tv_sec*1000000000u + (uint64_t)ts.tv_nsec;
}
static int cpu;
static int migrated;
__attribute__((noinline))
static uint64_t measure(const Bank *b, kernel *f, unsigned rounds) {
    uint64_t checksum=0;
    if (sched_getcpu()!=cpu) migrated=1;
    uint64_t start=now();
    for (unsigned r=0; r<rounds; ++r)
        for (unsigned i=0; i<b->count; ++i) {
            const Job *j=b->jobs+i;
            checksum += f(j->a,j->b,j->n);
        }
    uint64_t stop=now();
    if (sched_getcpu()!=cpu) migrated=1;
    if (stop<=start) { fputs("clock failure\n",stderr); exit(4); }
    sink=checksum;
    if (checksum != b->expected*rounds) { fputs("checksum failure\n",stderr); exit(3); }
    return stop-start;
}
static unsigned calibrate(Bank *b, kernel *f) {
    unsigned r=1;
    while (measure(b,f,r)<2000000 && r<(1u<<26)) r*=2;
    uint64_t a=measure(b,f,r), m=measure(b,f,r), z=measure(b,f,r);
    if (a>m) { uint64_t tmp=m; m=a; a=tmp; }
    if (m>z) m=z;
    if (a>m) m=a;
    uint64_t result=(18000000ull*r + m-1)/m;
    if (result>UINT32_MAX) abort();
    return (unsigned)result;
}
int main(int argc,char **argv) {
    if (argc!=4 || !__builtin_cpu_supports("avx2")) return 2;
    cpu=sched_getcpu();
    if (cpu<0) return 2;
    state=(uint32_t)strtoul(argv[1],NULL,10);
    banks[4].count=(unsigned)strtoul(argv[3],NULL,10);
    if (!state || banks[4].count<2 || banks[4].count>1024) return 2;
    if (atexit(cleanup)) return 2;
    for (unsigned t=0; t<NB; ++t) prepare(t);
    state=(uint32_t)strtoul(argv[2],NULL,10);
    if (!state) return 2;
    for (unsigned t=0; t<NB; ++t) {
        Bank *b=banks+t;
        for (unsigned a=0; a<2; ++a) b->rounds[a]=calibrate(b,arms[a]);
        for (unsigned i=0; i<BLOCKS; ++i) b->first[i]=i%2;
        shuffle(b->first,BLOCKS);
    }
    if (migrated) { fputs("migration during calibration\n",stderr); return 4; }
    puts("block,position,stratum,first,bank_size,scalar_rounds,avx2_rounds,scalar_total_ns,avx2_total_ns");
    unsigned invalid=0;
    for (int block=-WARM; block<BLOCKS; ) {
        unsigned order[NB], first[NB];
        uint64_t times[NB][2];
        for (unsigned j=0; j<NB; ++j) order[j]=j;
        shuffle(order,NB);
        migrated=0;
        for (unsigned pos=0; pos<NB; ++pos) {
            unsigned i=order[pos];
            Bank *b=banks+i;
            first[i]=block<0 ? random32()%2 : b->first[block];
            for (unsigned k=0; k<2; ++k) {
                unsigned a=first[i]^k;
                times[i][a]=measure(b,arms[a],b->rounds[a]);
            }
        }
        if (migrated) {
            fprintf(stderr,"discard whole block %d due to cpu migration\n",block);
            ++invalid; if (block<0 || invalid*10u > (unsigned)block+invalid) return 4;
            continue;
        }
        for (unsigned pos=0; pos<NB; ++pos) {
            unsigned i=order[pos];
            Bank *b=banks+i;
            printf("%d,%u,%s,%s,%u,%u,%u,%"PRIu64",%"PRIu64"\n",
                block,pos,b->name,first[i]?"avx2":"scalar",b->count,
                b->rounds[0],b->rounds[1],times[i][0],times[i][1]);
        }
        fflush(stdout);
        ++block;
    }
    return 0;
}
