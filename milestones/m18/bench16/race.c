#define _GNU_SOURCE
#include "incremental_map.h"
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* The previous provider is co-linked with renamed, text-identical symbols. */
extern __typeof__(cm_create) old_create;
extern __typeof__(cm_put) old_put;
extern __typeof__(cm_get) old_get;
extern __typeof__(cm_collect) old_collect;
extern __typeof__(cm_destroy) old_destroy;
extern __typeof__(cm_pin) old_pin;
extern __typeof__(cm_unpin) old_unpin;
extern __typeof__(cm_lookup) old_lookup;

#define CHECK(x) do { if (!(x)) {fprintf(stderr,"race.c:%d %s\n",__LINE__,#x);abort();} } while (0)
enum { PRE=8192, END=196608, GROUP=64, PERIOD=65536, MAXREADERS=7, INTERVAL=1024, EXACT=4096, BINS=EXACT+64 };
enum { M15, M16 };
enum { STEADY, ALLOC, INIT, COPY, PUBLISH, PHASES };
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
static unsigned impl, width, latency, nread;
static u64 cost[END];
static unsigned phase[END], volume[END], alloc_events, marks;
static size_t expected[END], actual[END];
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

/* Track exact requested bytes, including allocations in progress. Only map
   objects call these symbols directly. The harness uses static storage. */
extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);
typedef struct { void *ptr; size_t n; } Allocation;
static Allocation blocks[8192];
static size_t count,bytes,peak,allocated,released;
static bool track;
static pthread_mutex_t book=PTHREAD_MUTEX_INITIALIZER;
static void *note(void *p,size_t n) {
    if (!track) return p;
    CHECK(!pthread_mutex_lock(&book));
    CHECK(p && n && count<8192);
    for (size_t i=0;i<count;++i) CHECK(blocks[i].ptr!=p);
    blocks[count++]=(Allocation){p,n};
    if (count>1) {
        CHECK(alloc_events<END);
        actual[alloc_events++]=n;
    }
    bytes+=n;
    ++allocated;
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
        size_t i=0;
        while (i<count && blocks[i].ptr!=p) ++i;
        CHECK(i<count && bytes>=blocks[i].n);
        bytes-=blocks[i].n;
        ++released;
        blocks[i]=blocks[--count];
        CHECK(!pthread_mutex_unlock(&book));
    }
    __real_free(p);
}

/* Latency charges acquisition to the first operation and release to the last.
   Hits always have a nonzero value. A miss must preserve the zero fallback. */
static __attribute__((always_inline)) inline void
read_loop(Worker *p,bool old,bool timed) {
    size_t n=0;
    CMap *m=map;
    do {
        CMGuard *g=NULL;
        const Op *input=&p->trace[n%PERIOD];
        for (unsigned j=0;j<GROUP;++j) {
            u64 t=timed ? now() : 0;
            if (!j) { g=old ? old_pin(m) : cm_pin(m); CHECK(g); }
            size_t v=0;
            bool found=old ? old_lookup(g,input[j].key,&v) : cm_lookup(g,input[j].key,&v);
            if (j==GROUP-1) {
                if (old) old_unpin(g); else cm_unpin(g);
            }
            if (timed) tally(&p->cost,now()-t);
            CHECK(found==(input[j].value!=0) && v==input[j].value);
        }
        n+=GROUP;
    } while (!atomic_load(&stop));
    p->finish=now();
    p->count=n;
}
static void *reads(void *arg) {
    Worker *p=arg;
    begin(p);
    if (impl==M15) {
        if (latency) read_loop(p,true,true); else read_loop(p,true,false);
    } else {
        if (latency) read_loop(p,false,true); else read_loop(p,false,false);
    }
    return NULL;
}
static __attribute__((always_inline)) inline void writes(Worker *p,bool old,bool timed) {
    for (unsigned i=PRE;i<END;++i) {
        u64 t=timed ? now() : 0;
        bool ok=old ? old_put(map,pairs[i].key,pairs[i].value) : cm_put(map,pairs[i].key,pairs[i].value);
        if (timed) cost[i]=now()-t;
        CHECK(ok);
        if (!((i+1)%INTERVAL) && i+1!=END) atomic_store(&progress,i+1-PRE);
    }
    p->finish=now();
    atomic_store(&stop,true);
}
static void *inserts(void *arg) {
    Worker *p=arg;
    begin(p);
    if (impl==M15) {
        if (latency) writes(p,true,true); else writes(p,true,false);
    } else {
        if (latency) writes(p,false,true); else writes(p,false,false);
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
        s->freed=impl==M15 ? old_collect(map) : cm_collect(map);
        s->finish=now();
    }
    return n;
}

/* Reconstruct the shard schedule before timing. No instrumentation, oracle
   lookup or phase classification is needed inside cm_put. The allocator
   trace is checked against the entire predicted allocation sequence. */
static unsigned reference(void) {
    unsigned used[16]={0}, cap[16]={0}, prep=0, events=0;
    marks=0;
    alloc_events=0;
    for (unsigned i=0;i<END;++i) {
        unsigned shard=pairs[i].key%width;
        unsigned c=cap[shard], u=used[shard]++, q=(c+1)/8;
        unsigned next=c?2*c+1:15;
        bool pub=u==c/2, begin=c && u==2*q;
        phase[i]=pub ? PUBLISH : impl==M15 ? STEADY :
                 begin ? ALLOC : u<2*q ? STEADY : u<3*q ? INIT : COPY;
        volume[i]=c;
        if (!c || (impl==M15 ? pub : begin))
            expected[events++]=24+16*next;
        if (pub) cap[shard]=next;
        if (i<PRE) {
            if (c && pub) ++prep;
        } else if (pub || (impl==M16 && begin)) ++marks;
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
            for (unsigned i=PRE;i<END;++i) if (phase[i]==p) group[n++]=cost[i];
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
        for (unsigned i=PRE;i<END;++i)
            if (phase[i]==ALLOC || phase[i]==PUBLISH)
                printf("%u %u %u %lu\n",i+1,phase[i],volume[i],cost[i]);
}

static void run(void) {
    CHECK(impl<=M16 && (width==1 || width==16) && latency<=1 && nread<=MAXREADERS);
    size_t (*sweep)(CMap *)=impl==M15 ? old_collect : cm_collect;
    unsigned prep=reference();
    CHECK(!count && !bytes);
    allocated=released=peak=0;
    track=true;
    map=(impl==M15 ? old_create : cm_create)(width);
    CHECK(map);
    const size_t base=bytes;
    const unsigned num=PRE;
    for (unsigned i=0;i<num;++i)
        CHECK((impl==M15 ? old_put : cm_put)(map,pairs[i].key,pairs[i].value));
    size_t initial=sweep(map);
    CHECK(initial==prep && initial==released);
    const size_t pre=bytes;
    peak=bytes;
    for (unsigned i=0;i<nread;++i) {
        Worker *p=&reader[i];
        memset(&p->cost,0,sizeof p->cost);
        p->cpu=cpu[i%(ncpu-1)];
        p->fingerprint=p->misses=0;
        for (unsigned j=0;j<PERIOD;++j) {
            u64 x=(u64)i*PERIOD+j;
            p->trace[j]=mix(x+2*END)%20 ? pairs[mix(x+5*END)%num] : (Op){mix(x+8*END),0};
            p->fingerprint=mix(p->fingerprint^p->trace[j].key^p->trace[j].value);
            p->misses+=!p->trace[j].value;
        }
    }
    memset(cost,0,sizeof cost);
    writer.cpu=cpu[nread%(ncpu-1)];
    ready=0; progress=0; go=0; stop=false;
    for (unsigned i=0;i<nread;++i) CHECK(!pthread_create(&reader[i].thread,NULL,reads,&reader[i]));
    CHECK(!pthread_create(&writer.thread,NULL,inserts,&writer));
    while (atomic_load(&ready)!=nread+1) __builtin_ia32_pause();
    u64 target=now()+200000;
    atomic_store(&go,target);
    unsigned calls=nread ? collect() : 0;
    Histogram combined={0};
    for (unsigned i=0;i<nread;++i) {
        Worker *p=&reader[i];
        CHECK(!pthread_join(p->thread,NULL));
        for (unsigned j=0;j<BINS;++j) combined.bins[j]+=p->cost.bins[j];
        if (p->cost.max>combined.max) combined.max=p->cost.max;
    }
    CHECK(!pthread_join(writer.thread,NULL));
    size_t mid=bytes,high=peak,online=released-initial,after=sweep(map),final=bytes;
    CHECK(released==initial+online+after && sweep(map)==0);
    CHECK(alloc_events==allocated-1 && !memcmp(actual,expected,alloc_events*sizeof *actual));
    u64 checksum=0;
    for (unsigned i=0;i<END;++i) {
        size_t v=0;
        CHECK((impl==M15 ? old_get : cm_get)(map,pairs[i].key,&v) && v==pairs[i].value);
        checksum=mix(checksum^v^pairs[i].key);
    }
    (impl==M15 ? old_destroy : cm_destroy)(map);
    CHECK(!count && !bytes && allocated==released);
    track=false;
    printf("%lu %lu %zu %zu %zu %zu %zu %zu %zu %zu %zu %lu %u %u\n",
           writer.start-target,writer.finish-target,
           base,pre,high,mid,final,initial,online,after,allocated,checksum,calls,latency?marks:0);
    for (unsigned i=0;i<nread;++i)
        printf("%lu %lu %lu %lu %lu\n",reader[i].start-target,reader[i].finish-target,reader[i].count,
               reader[i].fingerprint,reader[i].misses);
    for (unsigned i=0;i<calls;++i)
        printf("%u %lu %lu %zu\n",scans[i].at,scans[i].start-target,scans[i].finish-target,scans[i].freed);
    dump(&combined); report();
    CHECK(!fflush(stdout));
}
int main(void) {
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) cpu[ncpu++]=i;
    CHECK(ncpu>=2);
    bind_cpu(cpu[ncpu-1]);
    for (unsigned i=0;i<END;++i) pairs[i]=(Op){mix(i+1),mix(i+1+END)};
    while (scanf("%u%u%u%u",&width,&latency,&nread,&impl)==4) run();
    CHECK(feof(stdin));
    return 0;
}
