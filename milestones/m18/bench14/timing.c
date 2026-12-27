#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "batch.h"
#include "atomic_map.h"

/* These are the archived M13 scalar symbols, renamed for co-linking. */
extern CMap *m13_create(size_t);
extern bool m13_put(CMap *,size_t,size_t);
extern bool m13_get(CMap *,size_t,size_t *);
extern void m13_destroy(CMap *);
extern __typeof__(cm_create) locked_create;
extern __typeof__(cm_get) locked_get;
extern __typeof__(cm_put) locked_put;
extern __typeof__(cm_collect) locked_collect;
extern __typeof__(cm_destroy) locked_destroy;

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "timing.c:%d %s\n", __LINE__, #x); abort(); } } while (0)
enum { KEYS=49152, CALLS=160000, SHARDS=16, MAX_THREADS=8 };
typedef struct {
    _Alignas(64) pthread_t thread;
    unsigned index;
    int cpu;
    uint64_t begin, end;
} Worker;

static CMRequest trace[CALLS];
static unsigned indices[CALLS];
static CMResult replies[CALLS];
static uint64_t elapsed[CALLS], sorted[CALLS];
static Worker workers[MAX_THREADS];
static size_t keys[KEYS], initial[KEYS], updated[KEYS];
static bool written[KEYS];
static unsigned cpu_count, nthreads;
static int cpus[CPU_SETSIZE];
static pthread_barrier_t gate;
static unsigned latency, atomic_mode, stop;
static uint64_t target;
static CMap *map;

static uint64_t mix(uint64_t x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}

/* Exclude all allocation and trace setup from the clock. Each prefilled
   key has exactly two possible valid values throughout the trial. */
static void prepare(unsigned hot, unsigned reads) {
    CHECK(hot<=1 && reads<=100);
    for (unsigned i=0;i<KEYS;++i) written[i]=false;
    for (unsigned i=0;i<CALLS;++i) {
        unsigned k=mix(i+1+2*KEYS)%KEYS;
        bool put=(i%100)*37%100>=reads;
        if (hot && mix(i+1+2*KEYS+CALLS)%10) k=0;
        if (!put && ! (mix(i+1+2*KEYS+2*CALLS)%20)) {
            /* mix is a permutation on uint64_t, so this key is absent. */
            indices[i]=KEYS;
            trace[i]=(CMRequest){mix(i+1+2*KEYS+3*CALLS),~(uint64_t)i,false};
        } else {
            indices[i]=k;
            trace[i]=(CMRequest){keys[k],put ? updated[k] : initial[k]^1u,put};
            if (put) written[k]=true;
        }
        replies[i]=(CMResult){0,false};
        if (latency) elapsed[i]=0;
    }
}

static void pin(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu,&set);
    CHECK(!sched_setaffinity(0,sizeof set,&set) && sched_getcpu()==cpu);
}
static void sync_gate(void) {
    int r=pthread_barrier_wait(&gate);
    CHECK(r==0 || r==PTHREAD_BARRIER_SERIAL_THREAD);
}
static uint64_t now(void) {
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;
}

/* All three branches call the direct production API with LTO disabled. The
   caller's input read and reply store are included for each method. */
static __attribute__((always_inline)) inline void issue(CMap *m, unsigned i, unsigned impl) {
    CMRequest in=trace[i];
    size_t v=in.value;
    bool ok;
    if (impl==2)
        ok=in.put ? locked_put(m,in.key,v) : locked_get(m,in.key,&v);
    else if (impl==1)
        ok=in.put ? cm_put(m,in.key,v) : cm_get(m,in.key,&v);
    else
        ok=in.put ? m13_put(m,in.key,v) : m13_get(m,in.key,&v);
    replies[i]=(CMResult){v,ok};
}
static __attribute__((always_inline)) inline void measure(CMap *m, unsigned begin, unsigned end, unsigned impl, bool clocked) {
    for (unsigned i=begin;i<end;++i) {
        uint64_t t=clocked ? now() : 0;
        issue(m,i,impl);
        if (clocked) elapsed[i]=now()-t;
    }
}
static void *worker(void *arg) {
    Worker *self=arg;
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    pin(self->cpu);
    unsigned begin=CALLS*self->index/nthreads;
    unsigned end=CALLS*(self->index+1)/nthreads;
    for (;;) {
        sync_gate();
        if (stop) return NULL;
        CMap *shared=map;
        unsigned clocked=latency, impl=atomic_mode;
        CHECK(sched_getcpu()==self->cpu);
        uint64_t t;
        do { t=now(); } while (t<target);
        self->begin=t;
        if (clocked) {
            if (impl==2) measure(shared,begin,end,2,true);
            else if (impl==1) measure(shared,begin,end,1,true);
            else measure(shared,begin,end,0,true);
        } else {
            if (impl==2) measure(shared,begin,end,2,false);
            else if (impl==1) measure(shared,begin,end,1,false);
            else measure(shared,begin,end,0,false);
        }
        self->end=now();
        CHECK(sched_getcpu()==self->cpu);
        sync_gate();
    }
}

static void run(unsigned hot, unsigned reads, unsigned impl, unsigned clocked) {
    CHECK(impl<=2 && clocked<=1);
    atomic_mode=impl;
    latency=clocked;
    prepare(hot,reads);
    map=(impl==2 ? locked_create : impl==1 ? cm_create : m13_create)(SHARDS);
    CHECK(map);
    for (unsigned i=0;i<KEYS;++i)
        CHECK((impl==2 ? locked_put : impl==1 ? cm_put : m13_put)(map,keys[i],initial[i]));

    if (impl==1) cm_collect(map);
    if (impl==2) locked_collect(map);
    target=now()+200000;
    sync_gate();
    sync_gate();

    uint64_t start=UINT64_MAX, late=0, finish=0, first=UINT64_MAX;
    unsigned misses=0, changed=0, puts=0, first_key=0, reads_done=0;
    for (unsigned j=0;j<nthreads;++j) {
        Worker *p=&workers[j];
        CHECK(target<=p->begin && p->begin<p->end);
        if (p->begin<start) start=p->begin;
        if (p->begin>late) late=p->begin;
        if (p->end>finish) finish=p->end;
        if (p->end<first) first=p->end;
        bool seen[KEYS]={0};
        for (unsigned i=CALLS*j/nthreads;i<CALLS*(j+1)/nthreads;++i) {
            unsigned k=indices[i];
            if (clocked) {
                if (trace[i].put) sorted[CALLS-1-puts]=elapsed[i];
                else sorted[reads_done]=elapsed[i];
            }
            reads_done+=!trace[i].put;
            first_key+=k==0;
            if (k==KEYS) {
                CHECK(!replies[i].ok && replies[i].value==trace[i].value);
                ++misses;
                continue;
            }
            CHECK(replies[i].ok);
            if (trace[i].put) {
                CHECK(replies[i].value==updated[k]);
                seen[k]=true;
                ++puts;
            } else if (replies[i].value==updated[k]) {
                CHECK(written[k] && (nthreads>1 || seen[k]));
                seen[k]=true;
                ++changed;
            } else CHECK(!seen[k] && replies[i].value==initial[k]);
        }
    }
    CHECK(puts+reads_done==CALLS && reads_done==CALLS*reads/100);
    uint64_t checksum=0;
    for (unsigned i=0;i<KEYS;++i) {
        size_t out=0;
        CHECK((impl==2 ? locked_get : impl==1 ? cm_get : m13_get)(map,keys[i],&out));
        CHECK(out==(written[i] ? updated[i] : initial[i]));
        checksum=mix(checksum^keys[i]^out);
    }
    (impl==2 ? locked_destroy : impl==1 ? cm_destroy : m13_destroy)(map);
    printf("%lu %lu %lu %lu %u %u %u %u %lu\n",finish-start,late-start,first-start,
           start-target,puts,misses,first_key,changed,checksum);
    if (clocked) CHECK(fwrite(sorted,sizeof sorted[0],CALLS,stdout)==CALLS);
    CHECK(!fflush(stdout));
}

int main(int argc, char **argv) {
    CHECK(argc==2);
    nthreads=(unsigned)strtoul(argv[1],NULL,10);
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    for (int i=0;i<CPU_SETSIZE;++i)
        if (CPU_ISSET(i,&allowed)) cpus[cpu_count++]=i;
    CHECK(nthreads>0 && nthreads<cpu_count && nthreads<=MAX_THREADS);
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    pin(cpus[cpu_count-1]);
    for (unsigned i=0;i<KEYS;++i) {
        keys[i]=mix(i+1);
        initial[i]=mix(KEYS+i+1);
        updated[i]=~initial[i];
        CHECK(keys[i] && updated[i]!=initial[i]);
    }
    CHECK(!pthread_barrier_init(&gate,NULL,nthreads+1));
    for (unsigned i=0;i<nthreads;++i) {
        workers[i].index=i;
        workers[i].cpu=cpus[i];
        CHECK(!pthread_create(&workers[i].thread,NULL,worker,workers+i));
    }
    unsigned hot,reads,impl,clocked;
    while (scanf("%u %u %u %u",&hot,&reads,&impl,&clocked)==4) run(hot,reads,impl,clocked);
    CHECK(feof(stdin));
    stop=1;
    sync_gate();
    for (unsigned i=0;i<nthreads;++i) CHECK(!pthread_join(workers[i].thread,NULL));
    CHECK(!pthread_barrier_destroy(&gate));
    return 0;
}
