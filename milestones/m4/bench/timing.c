/* One process per candidate, pinned by the Python controller. */
#define _GNU_SOURCE
#include "vec.h"
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr,"timing.c:%d: %s\n",__LINE__,#x); exit(2); } } while (0)
static const size_t sizes[] = {32,4096,65536,4096,65536};
static uint32_t payload[65536];
static volatile uint64_t sink;

static uint64_t now(void)
{
    struct timespec t;
    REQUIRE(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void clear(Vec *v)
{
    vec_destroy(v);
    REQUIRE(!v->data && !v->len && !v->cap);
}

static void build(Vec *v, size_t n)
{
    vec_init(v);
    for (size_t i=0; i<n; ++i) REQUIRE(vec_push(v,payload[i]));
    REQUIRE(v->len==n && v->cap==n && v->data);
}

/* Full oracle before each measured batch. Sample a changing position during
   the timed lifecycle because destruction invalidates the backing pointer. */
static uint64_t lifecycle(size_t n, unsigned rounds)
{
    Vec v;
    build(&v,n);
    REQUIRE(!memcmp(v.data,payload,n*sizeof(*payload)));
    clear(&v);
    uint64_t sum=0, start=now();
    for (unsigned r=0; r<rounds; ++r) {
        build(&v,n);
        size_t j=((size_t)r*1531u)&(n-1); /* n is a power of two */
        REQUIRE(v.data[j]==payload[j]);
        sum+=v.data[j];
        clear(&v);
    }
    uint64_t stop=now();
    sink=sum;
    REQUIRE(stop>start);
    return stop-start;
}

/* Every vector has exactly one growth event. Prepare a group of full vectors,
   then time only reserve(2*n), including allocation, copy and old-block free.
   Verify every live word and destroy the new allocations outside the timer. */
static uint64_t growth(size_t n, unsigned rounds)
{
    Vec v[16];
    const unsigned group=n==4096 ? 16 : 4;
    uint64_t total=0;
    for (unsigned r=0; r<rounds; ++r) {
        for (unsigned j=0; j<group; ++j) {
            vec_init(&v[j]);
            REQUIRE(vec_reserve(&v[j],n));
            REQUIRE(v[j].cap==n && v[j].len==0 && v[j].data);
            memcpy(v[j].data,payload,n*sizeof(*payload));
            v[j].len=n;
        }
        uint64_t start=now();
        for (unsigned j=0; j<group; ++j) REQUIRE(vec_reserve(&v[j],2*n));
        uint64_t stop=now();
        REQUIRE(stop>start);
        total+=stop-start;
        for (unsigned j=0; j<group; ++j) {
            REQUIRE(v[j].data && v[j].cap==2*n && v[j].len==n);
            REQUIRE(!memcmp(v[j].data,payload,n*sizeof(*payload)));
            clear(&v[j]);
        }
    }
    return total;
}

int main(void)
{
    unsigned task, rounds;
    uint32_t seed;
    const int cpu=sched_getcpu();
    REQUIRE(cpu>=0);
    while (scanf("%u %u %" SCNu32,&task,&rounds,&seed)==3) {
        REQUIRE(task < sizeof sizes/sizeof *sizes && rounds && seed);
        uint32_t input=seed;
        size_t n=sizes[task];
        for (size_t i=0; i<n; ++i) {
            seed ^= seed<<13;
            seed ^= seed>>17;
            seed ^= seed<<5;
            payload[i]=seed;
        }
        REQUIRE(sched_getcpu()==cpu);
        uint64_t elapsed=task<3 ? lifecycle(n,rounds) : growth(n,rounds);
        REQUIRE(sched_getcpu()==cpu);
        printf("%" PRIu64 " %d %u %u %" PRIu32 "\n",elapsed,cpu,task,rounds,input);
        REQUIRE(fflush(stdout)==0);
    }
    REQUIRE(feof(stdin));
    return 0;
}
