#define _GNU_SOURCE
#include "ring.h"
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"timing.c:%d: %s\n",__LINE__,#x); exit(2); } } while (0)
static uint32_t payload[4096], words[1024];
static uint64_t now(void)
{
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

/* Fixture construction uses a known page of words in logical FIFO order.
   Run outside timing and avoid relying on the candidate's own write helper. */
static void setup(Ring *r,size_t cap,size_t head,size_t len)
{
    ring_init(r);
    CHECK(ring_reserve(r,cap));
    CHECK(r->cap==cap && r->len==0 && r->head==0 && r->data);
    size_t first=cap-head;
    if (first>len) first=len;
    if (first) memcpy(r->data+head,payload,first*sizeof(*payload));
    if (len>first) memcpy(r->data,payload+first,(len-first)*sizeof(*payload));
    r->head=head;
    r->len=len;
}

static void clear(Ring *r)
{
    ring_destroy(r);
    CHECK(!r->data && !r->head && !r->len && !r->cap);
}

/* One job writes then drains a full ring. Advancing a full turn restores head.
   Alternate two payloads. No inline candidate calls or LTO. */
static uint64_t cycle(size_t n,size_t head,unsigned rounds)
{
    Ring r;
    setup(&r,n,head,0);
    uint64_t start=now();
    for (unsigned i=0;i<rounds;i++) {
        const uint32_t *src=payload+(i&1u)*n;
        CHECK(ring_write(&r,src,n));
        CHECK(ring_read(&r,words,n));
        CHECK(words[i&(n-1)]==src[i&(n-1)]);
    }
    uint64_t end=now();
    CHECK(end>start && r.head==head && r.len==0 && r.cap==n);
    CHECK(!memcmp(words,payload+((rounds-1)&1u)*n,n*sizeof(*words)));
    clear(&r);
    return end-start;
}

/* Eight wrapped full rings per batch. Time only allocate-copy-release. */
static uint64_t grow(unsigned rounds)
{
    Ring group[8];
    uint64_t total=0;
    for (unsigned i=0;i<rounds;i++) {
        for (unsigned j=0;j<8;j++) setup(&group[j],4096,3073+j,4096);
        uint64_t start=now();
        for (unsigned j=0;j<8;j++) CHECK(ring_reserve(&group[j],4097));
        uint64_t end=now();
        CHECK(end>start);
        total+=end-start;
        for (unsigned j=0;j<8;j++) {
            Ring *r=group+j;
            CHECK(r->head==0 && r->len==4096 && r->cap==8192);
            CHECK(!memcmp(r->data,payload,sizeof(payload)));
            clear(r);
        }
    }
    return total;
}

/* Both source offsets cross the end of the allocation. Reset only the logical
   length in each timed job. The duplicate occupies physical words [676,1188). */
static uint64_t append(unsigned rounds)
{
    Ring r;
    setup(&r,2048,1700,1024);
    uint64_t start=now();
    for (unsigned i=0;i<rounds;i++) {
        size_t k=127+(i&1u);
        r.len=1024;
        CHECK(ring_append(&r,k,512));
        CHECK(r.data[676+(i&511u)]==payload[k+(i&511u)]);
    }
    uint64_t end=now();
    CHECK(end>start && r.len==1536 && r.cap==2048 && r.head==1700);
    for (unsigned j=0;j<1024;j++) CHECK(r.data[(1700+j)%2048]==payload[j]);
    CHECK(!memcmp(r.data+676,payload+127+((rounds-1)&1u),512*sizeof(*payload)));
    clear(&r);
    return end-start;
}

int main(void)
{
    unsigned task,rounds;
    uint32_t seed;
    int cpu=sched_getcpu();
    CHECK(cpu>=0);
    while (scanf("%u %u %" SCNu32,&task,&rounds,&seed)==3) {
        CHECK(task<5 && rounds && seed);
        uint32_t nonce=seed;
        for (unsigned i=0;i<4096;i++) {
            seed^=seed<<13;
            seed^=seed>>17;
            seed^=seed<<5;
            payload[i]=seed;
        }
        CHECK(sched_getcpu()==cpu);
        uint64_t elapsed;
        switch (task) {
            case 0: elapsed=cycle(8,5,rounds); break;
            case 1: elapsed=cycle(1024,0,rounds); break;
            case 2: elapsed=cycle(1024,777,rounds); break;
            case 3: elapsed=grow(rounds); break;
            default: elapsed=append(rounds); break;
        }
        CHECK(sched_getcpu()==cpu);
        printf("%" PRIu64 " %d %u %u %" PRIu32 "\n",elapsed,cpu,task,rounds,nonce);
        CHECK(fflush(stdout)==0);
    }
    CHECK(feof(stdin));
    return 0;
}
