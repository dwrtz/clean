#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "cmap.h"

/* A separate compilation of the same wrapper, with all shards under lock 0. */
extern CMap *glob_create(size_t);
extern bool glob_put(CMap *, size_t, size_t);
extern bool glob_get(CMap *, size_t, size_t *);
extern void glob_destroy(CMap *);

typedef struct {
    size_t shards;
    CMap *(*create)(size_t);
    bool (*put)(CMap *, size_t, size_t);
    bool (*get)(CMap *, size_t, size_t *);
    void (*destroy)(CMap *);
} Impl;

static const Impl implementations[] = {
    {1, cm_create, cm_put, cm_get, cm_destroy},
    {16, glob_create, glob_put, glob_get, glob_destroy},
    {16, cm_create, cm_put, cm_get, cm_destroy},
};

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "timing.c:%d: %s\n", __LINE__, #x); abort(); } } while (0)
enum { KEYS = 49152, CALLS = 163840, MAX_THREADS = 8, WORKLOADS = 3 };
enum { UNIFORM, HOT, GROW };
typedef struct { size_t key, value; unsigned index, put; } Op;
typedef struct { size_t value; bool ok; } Reply;
typedef struct {
    _Alignas(64) pthread_t thread;
    unsigned index;
    int cpu;
    uint64_t begin, end;
} Worker;

static Op traces[WORKLOADS][CALLS];
static Reply replies[CALLS];
static Worker workers[MAX_THREADS];
static size_t keys[KEYS], initial[KEYS], updated[KEYS];
static bool written[WORKLOADS][KEYS];
static unsigned cpu_count, nthreads, total;
static int cpus[CPU_SETSIZE];
static pthread_barrier_t gate;
static const Impl *impl;
static const Op *trace;
static CMap *map;

static uint64_t mix(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static void build_traces(void) {
    /* Each xor-shift and odd multiplication is invertible, and mix(0)=0. */
    for (unsigned i=0; i<KEYS; ++i) {
        keys[i] = mix(i + 1);
        initial[i] = mix(KEYS + i + 1);
        updated[i] = ~initial[i];
        CHECK(keys[i] != 0 && updated[i] != initial[i]);
    }
    for (unsigned w=0; w<WORKLOADS; ++w) {
        unsigned count = w==GROW ? KEYS : CALLS;
        for (unsigned i=0; i<count; ++i) {
            unsigned index = w==GROW ? i : mix(i+1+2*KEYS) % KEYS;
            if (w==HOT && mix(i+1+2*KEYS+CALLS) % 10 != 0) index=0;
            unsigned put = w==GROW || i%5==0;
            traces[w][i] = (Op){keys[index],updated[index],index,put};
            if (put) written[w][index]=true;
        }
    }
}

static void pin(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    CHECK(!sched_setaffinity(0,sizeof set,&set) && sched_getcpu()==cpu);
}

static void sync_gate(void) {
    int r = pthread_barrier_wait(&gate);
    CHECK(r==0 || r==PTHREAD_BARRIER_SERIAL_THREAD);
}

static uint64_t now(void) {
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static void *worker(void *arg) {
    Worker *self = arg;
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    pin(self->cpu);
    for (;;) {
        sync_gate();
        if (!total) return NULL;
        unsigned begin = total * self->index / nthreads;
        unsigned end = total * (self->index + 1) / nthreads;
        const Impl *ops = impl;
        const Op *input = trace;
        CMap *shared = map;
        CHECK(sched_getcpu()==self->cpu);
        self->begin = now();
        for (unsigned i=begin; i<end; ++i) {
            size_t value=0;
            bool ok = input[i].put ? ops->put(shared,input[i].key,input[i].value)
                                   : ops->get(shared,input[i].key,&value);
            replies[i] = (Reply){value,ok};
        }
        self->end = now();
        CHECK(sched_getcpu()==self->cpu);
        sync_gate();
    }
}

static void run(unsigned w, unsigned m) {
    CHECK(w<WORKLOADS && m<sizeof implementations/sizeof implementations[0]);
    total = w==GROW ? KEYS : CALLS;
    trace = traces[w];
    impl = &implementations[m];
    map = impl->create(impl->shards);
    CHECK(map);
    if (w!=GROW)
        for (unsigned i=0; i<KEYS; ++i)
            CHECK(impl->put(map,keys[i],initial[i]));
    for (unsigned i=0; i<total; ++i) replies[i]=(Reply){0,false};
    sync_gate();
    sync_gate();

    uint64_t start = UINT64_MAX, late = 0, finish = 0, first = UINT64_MAX;
    unsigned changed_reads=0, puts=0, first_key=0;
    for (unsigned j=0; j<nthreads; ++j) {
        Worker *p=&workers[j];
        CHECK(p->begin<p->end);
        if (p->begin<start) start=p->begin;
        if (p->begin>late) late=p->begin;
        if (p->end>finish) finish=p->end;
        if (p->end<first) first=p->end;
        /* Validate outside the timed interval. Each key changes at most once.
           Once this thread sees the new value it must never see the old one. */
        bool seen[KEYS]={0};
        for (unsigned i=total*j/nthreads; i<total*(j+1)/nthreads; ++i) {
            unsigned k=trace[i].index;
            CHECK(replies[i].ok);
            first_key += k==0;
            if (trace[i].put) {
                seen[k]=true;
                ++puts;
            } else if (replies[i].value==updated[k]) {
                CHECK(written[w][k]);
                seen[k]=true;
                ++changed_reads;
            } else CHECK(!seen[k] && replies[i].value==initial[k]);
        }
    }
    uint64_t checksum=0;
    for (unsigned i=0; i<KEYS; ++i) {
        size_t out=0;
        CHECK(impl->get(map,keys[i],&out));
        CHECK(out==(written[w][i] ? updated[i] : initial[i]));
        checksum=mix(checksum ^ keys[i] ^ out);
    }
    impl->destroy(map);
    printf("%lu %lu %lu %u %u %u %u %lu\n",finish-start,late-start,first-start,
           total,puts,first_key,changed_reads,checksum);
    CHECK(!fflush(stdout));
}

int main(int argc, char **argv) {
    CHECK(argc==2);
    nthreads=(unsigned)strtoul(argv[1],NULL,10);
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    for (int i=0; i<CPU_SETSIZE; ++i)
        if (CPU_ISSET(i,&allowed)) cpus[cpu_count++]=i;
    CHECK(nthreads>0 && nthreads<=cpu_count && nthreads<=MAX_THREADS);
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    pin(cpus[cpu_count-1]);
    build_traces();
    CHECK(!pthread_barrier_init(&gate,NULL,nthreads+1));
    for (unsigned i=0; i<nthreads; ++i) {
        workers[i].index=i;
        workers[i].cpu=cpus[i];
        CHECK(!pthread_create(&workers[i].thread,NULL,worker,&workers[i]));
    }
    unsigned w,m;
    while (scanf("%u %u",&w,&m)==2) run(w,m);
    CHECK(feof(stdin));
    total=0;
    sync_gate();
    for (unsigned i=0; i<nthreads; ++i) CHECK(!pthread_join(workers[i].thread,NULL));
    CHECK(!pthread_barrier_destroy(&gate));
    return 0;
}
