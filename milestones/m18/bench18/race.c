#define _GNU_SOURCE
#include "delayed_map.h"
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Five co-linked controls have renamed, text-identical symbols. */
#define DECLARE(name) extern __typeof__(cm_##name) old_##name, inc_##name, seg_##name, fast_##name, small_##name
DECLARE(create);
DECLARE(put);
DECLARE(get);
DECLARE(collect);
DECLARE(destroy);
DECLARE(pin);
DECLARE(unpin);
DECLARE(lookup);
#define FN(which,name) ((which)==M15 ? old_##name : (which)==M16 ? inc_##name : \
                        (which)==M17 ? seg_##name : (which)==FAST ? fast_##name : \
                        (which)==SMALL ? small_##name : cm_##name)

#define CHECK(x) do { if (!(x)) {fprintf(stderr,"race.c:%d %s\n",__LINE__,#x);abort();} } while (0)
enum { PRE=8192, END=262144, STREAM=196608, GROUP=64, PERIOD=65536, MAXREADERS=7, INTERVAL=1024, EXACT=4096, BINS=EXACT+64 };
enum { M15, M16, M17, FAST, SMALL, M18 };
enum { STEADY, ALLOC, INIT, COPY, PUBLISH, SEGMENT, PHASES };
typedef uint64_t u64;
typedef struct { size_t key,value; } Op;
typedef struct { u64 bins[BINS], max; } Histogram;
typedef struct {
    _Alignas(64) pthread_t thread;
    int cpu;
    Op trace[PERIOD];
    Histogram cost;
    u64 count, start, finish, fingerprint, misses;
} Worker;

static Op pairs[END];
static Worker reader[MAXREADERS], writer;
static unsigned impl, width, latency, nread, limit;
static bool fixed;
enum { READS=1048576, TIMED_READS=262144 };
static u64 cost[END];
static unsigned phase[END], volume[END], alloc_events, marks;
typedef struct { unsigned step; size_t bytes; } Event;
static Event expected[8192];
#ifdef ACCOUNT
static Event actual[8192];
#endif
static unsigned expected_count;
#ifdef ACCOUNT
static _Thread_local unsigned step;
#endif
static CMap *map;
static _Alignas(64) _Atomic unsigned ready;
static _Alignas(64) _Atomic bool stop;
static _Alignas(64) _Atomic unsigned progress;
static _Alignas(64) _Atomic u64 go;
static int cpu[CPU_SETSIZE], ncpu;

static u64 mix(u64 x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
static u64 now(void) {
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (u64)t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;
}
static void bind_cpu(int i) {
    cpu_set_t set;
    CPU_ZERO(&set); CPU_SET(i,&set);
    CHECK(!sched_setaffinity(0,sizeof set,&set) && sched_getcpu()==i);
}
static void begin(Worker *p) {
    bind_cpu(p->cpu);
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    ++ready;
    u64 target;
    while (!(target=atomic_load(&go))) __builtin_ia32_pause();
    do p->start=now(); while (p->start<target);
}
static inline void tally(Histogram *h,u64 n) {
    CHECK(n);
    if (n>h->max) h->max=n;
    ++h->bins[n<EXACT ? n : EXACT+63-__builtin_clzll(n)];
}
static void dump(const Histogram *h) {
    printf("%lu",h->max);
    for (int i=1;i<BINS;++i) if (h->bins[i]) printf(" %d %lu",i,h->bins[i]);
    putchar('\n');
}

#ifdef ACCOUNT
/* Track exact requested bytes, including allocations in progress. Only map
   objects call these symbols directly. The harness uses static storage. */
extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);
/* One index per request. Chaining keeps a segment allocation or release
   from requiring a linear scan across thousands of outstanding blocks. */
typedef struct { void *ptr; size_t n; unsigned next; } Allocation;
static Allocation blocks[8192];
static unsigned heads[16384];
static size_t count,bytes,peak,allocated,released;
static bool track;
static pthread_mutex_t book=PTHREAD_MUTEX_INITIALIZER;
static unsigned *find(void *p) {
    unsigned *link=&heads[mix((uintptr_t)p)%16384];
    while (*link && blocks[*link].ptr!=p) link=&blocks[*link].next;
    return link;
}
static void *note(void *p,size_t n) {
    if (!track) return p;
    CHECK(!pthread_mutex_lock(&book));
    CHECK(p && n && allocated<8191);
    unsigned *link=find(p);
    CHECK(!*link);
    *link=++allocated;
    blocks[*link]=(Allocation){p,n,0};
    if (allocated!=1)
        actual[alloc_events++]=(Event){step,n};
    bytes+=n;
    ++count;
    if (bytes>peak) peak=bytes;
    CHECK(!pthread_mutex_unlock(&book));
    return p;
}
void *__wrap_malloc(size_t n) { return note(__real_malloc(n),n); }
void *__wrap_calloc(size_t n,size_t s) { return note(__real_calloc(n,s),n*s); }
void *__wrap_aligned_alloc(size_t a,size_t n) { return note(__real_aligned_alloc(a,n),n); }
void __wrap_free(void *p) {
    if (p && track) {
        CHECK(!pthread_mutex_lock(&book));
        unsigned *link=find(p);
        CHECK(*link && bytes>=blocks[*link].n && count);
        bytes-=blocks[*link].n;
        *link=blocks[*link].next;
        --count;
        ++released;
        CHECK(!pthread_mutex_unlock(&book));
    }
    __real_free(p);
}

#endif
/* Latency charges acquisition to the first operation and release to the last.
   Hits always have a nonzero value. A miss must preserve the zero fallback. */
static __attribute__((always_inline)) inline void
read_loop(Worker *p,unsigned which,bool timed) {
    size_t n=0;
    CMap *m=map;
    do {
        CMGuard *g=NULL;
        const Op *input=&p->trace[n%PERIOD];
        for (unsigned j=0;j<GROUP;++j) {
            u64 t=timed ? now() : 0;
            if (!j) { g=FN(which,pin)(m); CHECK(g); }
            size_t v=0;
            bool found=FN(which,lookup)(g,input[j].key,&v);
            if (j==GROUP-1) {
                FN(which,unpin)(g);
            }
            if (timed) tally(&p->cost,now()-t);
            CHECK(found==(input[j].value!=0) && v==input[j].value);
        }
        n+=GROUP;
    } while (fixed ? n < (timed ? TIMED_READS : READS) : !atomic_load(&stop));
    p->finish=now();
    p->count=n;
}
static void *reads(void *arg) {
    Worker *p=arg;
    begin(p);
    switch (impl) {
        case M15: if (latency) read_loop(p,M15,true); else read_loop(p,M15,false); break;
        case M16: if (latency) read_loop(p,M16,true); else read_loop(p,M16,false); break;
        case FAST: if (latency) read_loop(p,FAST,true); else read_loop(p,FAST,false); break;
        case SMALL: if (latency) read_loop(p,SMALL,true); else read_loop(p,SMALL,false); break;
        case M18: if (latency) read_loop(p,M18,true); else read_loop(p,M18,false); break;
        case M17: if (latency) read_loop(p,M17,true); else read_loop(p,M17,false); break;
    }
    return NULL;
}
static __attribute__((always_inline)) inline void writes(Worker *p,unsigned which,bool timed) {
    for (unsigned i=PRE;i<limit;++i) {
#ifdef ACCOUNT
        step=i+1;
#endif
        u64 t=timed ? now() : 0;
        bool ok=FN(which,put)(map,pairs[i].key,pairs[i].value);
        if (timed) cost[i]=now()-t;
        CHECK(ok);
        if (!((i+1)%INTERVAL) && i+1!=limit) atomic_store(&progress,i+1-PRE);
    }
    p->finish=now();
    atomic_store(&stop,true);
}
static void *inserts(void *arg) {
    Worker *p=arg;
    begin(p);
    switch (impl) {
        case M15: if (latency) writes(p,M15,true); else writes(p,M15,false); break;
        case M16: if (latency) writes(p,M16,true); else writes(p,M16,false); break;
        case FAST: if (latency) writes(p,FAST,true); else writes(p,FAST,false); break;
        case SMALL: if (latency) writes(p,SMALL,true); else writes(p,SMALL,false); break;
        case M18: if (latency) writes(p,M18,true); else writes(p,M18,false); break;
        case M17: if (latency) writes(p,M17,true); else writes(p,M17,false); break;
    }
    return NULL;
}
typedef struct { unsigned at; u64 start, finish; size_t freed; } Scan;
static Scan scans[(END-PRE)/INTERVAL];

/* This loop never pauses the writer or tells readers to drop their guards.
   Coalesce notifications if the collector falls behind. */
static unsigned collect(void) {
    unsigned previous=0,n=0;
    while (!atomic_load(&stop)) {
        unsigned ticket=atomic_load(&progress);
        if (ticket==previous) { __builtin_ia32_pause(); continue; }
        previous=ticket;
        Scan *s=&scans[n++];
        s->at=ticket;
        s->start=now();
        s->freed=FN(impl,collect)(map);
        s->finish=now();
    }
    return n;
}

/* Reconstruct the shard schedule before timing. No instrumentation, oracle
   lookup or phase classification is needed inside cm_put. The allocator
   trace is checked against the predicted sequence only in the separate
   accounting executable. The timed executable has no allocator wrappers. */
static unsigned reference(void) {
    unsigned used[16]={0}, cap[16]={0}, prep=0;
    marks=0;
    alloc_events=expected_count=0;
    for (unsigned i=0;i<limit;++i) {
        unsigned shard=pairs[i].key%width;
        unsigned c=cap[shard], u=used[shard]++, q=(c+1)/8;
        unsigned next=c?2*c+1:15;
        unsigned clear=impl==M16 ? 16 : impl==SMALL ? 32 : 64;
        unsigned scan=impl==M16 ? 8 : impl==M17 || impl==FAST ? 32 : 16;
        unsigned copy=4*q-(8*q+scan-1)/scan;
        unsigned start=copy-(16*q+clear-1)/clear;
        bool pub=u==c/2, begin=c && u==start && impl!=M15;
        bool create=!c || (impl==M15 ? pub : begin);
        phase[i]=pub ? PUBLISH : impl==M15 || u<start ? STEADY :
                 begin ? ALLOC : u<copy ? INIT : COPY;
        volume[i]=c;
        if (create)
            expected[expected_count++]=(Event){i+1,impl!=M17 ? 24+16*next : 32+8*((next+1023)/1024)};
        if (impl==M17 && (!c || (start<=u && u<copy))) {
            unsigned from=(u-start)*clear;
            if (from<next && from%1024==0) {
                unsigned cells=next-from<1024 ? next-from : 1024;
                expected[expected_count++]=(Event){i+1,16*cells};
                if (!create) phase[i]=SEGMENT;
            }
        }
        CHECK(expected_count<8191);
        if (pub) cap[shard]=next;
        if (i<PRE) {
            if (c && pub) ++prep;
        } else if (pub || begin || phase[i]==SEGMENT) ++marks;
    }
    return prep;
}

static int cmp(const void *a,const void *b) {
    u64 x=*(const u64 *)a, y=*(const u64 *)b;
    return (x>y)-(x<y);
}

/* Exact sparse distributions. Keep every publication and allocation
   duration with its original insertion index as well. */
static void report(void) {
    static u64 group[END];
    for (unsigned p=0;p<PHASES;++p) {
        size_t n=0;
        if (latency)
            for (unsigned i=PRE;i<limit;++i) if (phase[i]==p) group[n++]=cost[i];
        qsort(group,n,sizeof *group,cmp);
        printf("%lu",n ? group[n-1] : 0);
        for (size_t i=0;i<n;) {
            size_t j=i+1;
            while (j<n && group[i]==group[j]) ++j;
            printf(" %lu %lu",group[i],j-i);
            i=j;
        }
        putchar('\n');
    }
    if (latency)
        for (unsigned i=PRE;i<limit;++i)
            if (phase[i]==ALLOC || phase[i]==PUBLISH || phase[i]==SEGMENT)
                printf("%u %u %u %lu\n",i+1,phase[i],volume[i],cost[i]);
}

static void run(void) {
    CHECK((limit==STREAM || (limit==END && width==1)) && impl<=M18 && (width==1 || width==16) && latency<=1 && nread<=MAXREADERS);
    size_t (*sweep)(CMap *)=FN(impl,collect);
    unsigned prep=reference();
#ifdef ACCOUNT
    CHECK(!fixed && !count && !bytes);
    allocated=released=peak=0;
    track=true;
#endif
    map=FN(impl,create)(width);
    CHECK(map);
#ifdef ACCOUNT
    size_t base=bytes;
#else
    size_t base=0, pre=0;
#endif
    const unsigned num=fixed ? limit : PRE;
    for (unsigned i=0;i<num;++i) {
#ifdef ACCOUNT
        step=i+1;
#endif
        CHECK(FN(impl,put)(map,pairs[i].key,pairs[i].value));
    }
    size_t initial=sweep(map);
    CHECK(fixed || initial==prep);
#ifdef ACCOUNT
    size_t pre=bytes;
    peak=bytes;
#endif
    for (unsigned i=0;i<nread;++i) {
        Worker *p=&reader[i];
        memset(&p->cost,0,sizeof p->cost);
        p->cpu=cpu[i%(ncpu-1)];
        p->fingerprint=p->misses=0;
        for (unsigned j=0;j<PERIOD;++j) {
            u64 x=(u64)i*PERIOD+j;
            p->trace[j]=mix(x+2*STREAM)%20 ? pairs[mix(x+5*STREAM)%num] : (Op){mix(x+8*STREAM),0};
            p->fingerprint=mix(p->fingerprint^p->trace[j].key^p->trace[j].value);
            p->misses+=!p->trace[j].value;
        }
    }
    memset(cost,0,sizeof cost);
    writer.cpu=cpu[nread%(ncpu-1)];
    ready=0; progress=0; go=0; stop=false;
    for (unsigned i=0;i<nread;++i) CHECK(!pthread_create(&reader[i].thread,NULL,reads,&reader[i]));
    if (!fixed) CHECK(!pthread_create(&writer.thread,NULL,inserts,&writer));
    while (atomic_load(&ready)!=nread+!fixed) __builtin_ia32_pause();
    u64 target=now()+200000;
    atomic_store(&go,target);
    unsigned calls=nread && !fixed ? collect() : 0;
    Histogram combined={0};
    for (unsigned i=0;i<nread;++i) {
        Worker *p=&reader[i];
        CHECK(!pthread_join(p->thread,NULL));
        for (unsigned j=0;j<BINS;++j) combined.bins[j]+=p->cost.bins[j];
        if (p->cost.max>combined.max) combined.max=p->cost.max;
    }
    if (!fixed) CHECK(!pthread_join(writer.thread,NULL));
    else {
        writer.start=writer.finish=target;
        CHECK(nread);
    }
#ifdef ACCOUNT
    size_t mid=bytes,high=peak;
#else
    size_t mid=0,high=0,allocated=0;
#endif
    size_t online=0,after=sweep(map);
#ifdef ACCOUNT
    size_t final=bytes;
#else
    size_t final=0;
#endif
    for (unsigned j=0;j<calls;++j) online+=scans[j].freed;
    CHECK(sweep(map)==0);
    u64 sequence=0;
#ifdef ACCOUNT
    CHECK(alloc_events==allocated-1 && expected_count==alloc_events);
    for (unsigned i=0;i<alloc_events;++i) {
        CHECK(actual[i].step==expected[i].step && actual[i].bytes==expected[i].bytes);
        sequence=mix(sequence^((u64)actual[i].step<<32)^actual[i].bytes);
    }
#endif
    u64 checksum=0;
    for (unsigned i=0;i<limit;++i) {
        size_t v=0;
        CHECK(FN(impl,get)(map,pairs[i].key,&v) && v==pairs[i].value);
        checksum=mix(checksum^v^pairs[i].key);
    }
    FN(impl,destroy)(map);
#ifdef ACCOUNT
    CHECK(!count && !bytes && allocated==released);
    track=false;
#endif
    printf("%lu %lu %zu %zu %zu %zu %zu %zu %zu %zu %zu %lu %lu %u %u\n",
           writer.start-target,writer.finish-target,
           base,pre,high,mid,final,initial,online,after,allocated,checksum,sequence,calls,latency&&!fixed?marks:0);
    for (unsigned i=0;i<nread;++i)
        printf("%lu %lu %lu %lu %lu\n",reader[i].start-target,reader[i].finish-target,reader[i].count,
               reader[i].fingerprint,reader[i].misses);
    for (unsigned i=0;i<calls;++i)
        printf("%u %lu %lu %zu\n",scans[i].at,scans[i].start-target,scans[i].finish-target,scans[i].freed);
    dump(&combined); if (fixed) {latency=0; marks=0;} report();
    CHECK(!fflush(stdout));
}
#ifdef ACCOUNT
/* Pause between portions of one continuous growth cycle and force a sweep.
   Verify that all built keys are still visible before resuming insertion. */
static void curve(void) {
    CHECK(impl<=M18 && !count);
    allocated=released=peak=alloc_events=0;
    track=true;
    map=FN(impl,create)(1);
    CHECK(map);
    for (step=1;step<=262145;++step) {
        CHECK(FN(impl,put)(map,mix(step),mix(step+STREAM)));
        if (step<131072 || (step%4096 && step!=131073 && step!=131136 && step!=131137 &&
                          step!=196609 && step!=212993 && step!=229377 && step!=229392 && step!=229393 &&
                          step!=245761 && step!=262143 && step!=262145)) continue;
        FN(impl,collect)(map);
        CHECK(!FN(impl,collect)(map));
        for (unsigned j=1;j<=step;++j) {
            size_t v=0;
            CHECK(FN(impl,get)(map,mix(j),&v) && v==mix(j+STREAM));
        }
        printf("%u %zu %zu\n",step,bytes,count);
    }
    FN(impl,destroy)(map);
    CHECK(!count && !bytes && allocated==released);
    track=false;
}
#endif
int main(void) {
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) cpu[ncpu++]=i;
    CHECK(ncpu>=2);
    bind_cpu(cpu[ncpu-1]);
    for (unsigned i=0;i<END;++i) pairs[i]=(Op){mix(i+1),mix(i+1+STREAM)};
    while (scanf("%u%u%u%u%u",&width,&latency,&nread,&impl,&limit)==5) {
        fixed=latency>=2;
        latency%=2;
        if (width) run();
#ifdef ACCOUNT
        else curve();
#else
        else abort();
#endif
    }
    CHECK(feof(stdin));
    return 0;
}
