/* Wrap direct calls using GNU ld, or at source level on Darwin. Private
   allocations inside system libraries are outside this check. */
#define _POSIX_C_SOURCE 200809L
#include "cl48_async.h"
#include <errno.h>
#include <pthread.h>
#include "bell.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr,"lifetime.c:%d: %s\n",__LINE__,#expr); abort(); \
} } while (0)

enum { CHANNELS=16, HELPERS=3 };
enum failure { NONE, ALLOCATION, SEMAPHORE, THREAD };
enum phase { STARTUP, PROCESS, SHUTDOWN };
typedef struct {
    pthread_t tid;
    cl48_bell *sem;
    int started, joined;
} slot;

static pthread_t owner;
typedef struct {
    enum phase phase;
    enum failure fault;
    unsigned index, attempts, created, joined, initialized, destroyed, freed;
    size_t bytes;
    void *base[2];
    slot worker[HELPERS];
} ledger;
static ledger audit;

#ifdef __APPLE__
#define __real_aligned_alloc aligned_alloc
#define __real_free free
#define __real_pthread_create pthread_create
#define __real_pthread_join pthread_join
#define __real_sem_destroy bell_destroy
static int __real_sem_init(cl48_bell *sem, int shared, unsigned value) {
    CHECK(!shared && !value);
    return bell_init(sem);
}
#else
void *__real_aligned_alloc(size_t, size_t);
void __real_free(void *);
int __real_sem_init(sem_t *, int, unsigned);
int __real_sem_destroy(sem_t *);
int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __real_pthread_join(pthread_t, void **);
#endif

/* All aligned blocks must originate on the control thread at startup.
   Enforce this even on a late helper returning during shutdown. */
static _Noreturn void unexpected(const char *name) {
    fprintf(stderr,"Unexpected direct allocation via %s\n",name);
    abort();
}
void *__wrap_malloc(size_t n) { (void)n; unexpected(__func__); }
void *__wrap_calloc(size_t n, size_t s) { (void)n; (void)s; unexpected(__func__); }
void *__wrap_realloc(void *p, size_t n) { (void)p; (void)n; unexpected(__func__); }
int __wrap_posix_memalign(void **p, size_t a, size_t n) {
    (void)p; (void)a; (void)n; unexpected(__func__);
}

static int inject(enum failure fault, unsigned index) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.phase==STARTUP);
    if (audit.fault!=fault || audit.index!=index) return 0;
    audit.phase=SHUTDOWN; /* cl48_create must unwind before returning NULL */
    return 1;
}

void *__wrap_aligned_alloc(size_t alignment, size_t size) {
    if (inject(ALLOCATION,audit.attempts)) { ++audit.attempts; errno=ENOMEM; return NULL; }
    CHECK(++audit.attempts<=2 && alignment==64 && size && size%alignment==0);
    audit.bytes+=size;
    void *p=__real_aligned_alloc(alignment,size);
    CHECK(p);
    audit.base[audit.attempts-1]=p;
    return p;
}

void __wrap_free(void *p) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.phase==SHUTDOWN);
    unsigned i=p==audit.base[0] ? 0 : 1;
    CHECK(p && p==audit.base[i]);
    CHECK(audit.joined==audit.created && audit.destroyed==audit.initialized);
    ++audit.freed;
    audit.base[i]=NULL;
    __real_free(p);
}

int __wrap_sem_init(cl48_bell *sem, int shared, unsigned value) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.initialized<HELPERS);
    if (inject(SEMAPHORE,audit.initialized)) { errno=ENOSPC; return -1; }
    CHECK(__real_sem_init(sem,shared,value)==0);
    audit.worker[audit.initialized++].sem=sem;
    return 0;
}

int __wrap_sem_destroy(cl48_bell *sem) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.phase==SHUTDOWN);
    unsigned i=0;
    while (i<audit.initialized && audit.worker[i].sem!=sem) ++i;
    CHECK(i<audit.initialized && sem);
    CHECK(!audit.worker[i].started || audit.worker[i].joined);
    CHECK(__real_sem_destroy(sem)==0);
    audit.worker[i].sem=NULL;
    ++audit.destroyed;
    return 0;
}

int __wrap_pthread_create(pthread_t *tid, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.created<HELPERS);
    if (inject(THREAD,audit.created)) return EAGAIN;
    CHECK(__real_pthread_create(tid,attr,entry,arg)==0);
    slot *w=&audit.worker[audit.created++];
    w->tid=*tid;
    w->started=1;
    return 0;
}

int __wrap_pthread_join(pthread_t tid, void **result) {
    CHECK(pthread_equal(owner,pthread_self()) && audit.phase==SHUTDOWN);
    unsigned i=0;
    while (i<audit.created && (audit.worker[i].joined ||
                              !pthread_equal(audit.worker[i].tid,tid))) ++i;
    CHECK(i<audit.created);
    CHECK(__real_pthread_join(tid,result)==0);
    audit.worker[i].joined=1;
    ++audit.joined;
    return 0;
}

static void exercise(cl48 *s, unsigned helpers) {
    static float data[CHANNELS*CL48_TILE];
    float *planes[CHANNELS];
    for (unsigned i=0;i<CHANNELS;i++) planes[i]=data+i*CL48_TILE;
    for (unsigned i=0;i<CHANNELS*CL48_TILE;i++) data[i]=(float)(i%97)/97.0f;
    CHECK(cl48_bytes(s)==audit.bytes);
    size_t m=cl48_predict(s,CL48_TILE);
    CHECK(m>0 && m<=CL48_TILE && cl48_interleaved(s,data,CL48_TILE)==m);
    cl48_stats prior=cl48_counters(s);
    CHECK(prior.dispatched==helpers);

    /* A second dispatch to every slot proves each first job finished.
       The caller may have recomputed every result. Allow arbitrary delays
       without assuming any scheduling win or using a library test hook. */
    long pause_ns=100000;
    for (;;) {
        if (helpers) nanosleep(&(struct timespec){0,pause_ns},NULL);
        m=cl48_predict(s,CL48_TILE);
        CHECK(m>0 && m<=CL48_TILE && cl48_planar(s,planes,CL48_TILE)==m);
        cl48_stats now=cl48_counters(s);
        CHECK(now.completed+now.recomputed==now.dispatched);
        if (now.dispatched-prior.dispatched==helpers) break;
        prior=now;
        if (pause_ns<50000000) pause_ns*=2;
    }
    cl48_reset(s);
    CHECK(cl48_counters(s).dispatched==0 && cl48_predict(s,1)==1);
    CHECK(cl48_interleaved(s,data,1)==1 && cl48_planar(s,NULL,0)==0);
}

static void trial(unsigned helpers, unsigned flags, cl48_quality quality,
                  enum failure fault, unsigned index) {
    audit=(ledger){.phase=STARTUP,.fault=fault,.index=index};
    cl48 *s=cl48_create(CHANNELS,helpers+1,quality,flags);
    if (fault==NONE) {
        CHECK(s && audit.phase==STARTUP);
        audit.phase=PROCESS;
        exercise(s,helpers);
        audit.phase=SHUTDOWN;
        cl48_destroy(s);
    } else CHECK(!s && audit.phase==SHUTDOWN);
    unsigned created=fault==NONE ? helpers : index;
    unsigned sems=(flags&CL48_SPIN) ? 0 : created+(fault==THREAD);
    CHECK(audit.attempts==1 && audit.freed==(fault!=ALLOCATION) && !audit.base[0]);
    CHECK(audit.created==created && audit.joined==created);
    CHECK(audit.initialized==sems && audit.destroyed==sems);
}

static void async_trial(unsigned flags, enum failure fault, unsigned index) {
    audit=(ledger){.phase=STARTUP,.fault=fault,.index=index};
    cl48_async_config cfg=cl48_async_defaults(CHANNELS);
    cfg.threads=HELPERS+1; cfg.flags=flags;
    cfg.target=160; cfg.max_pull=128;
    cl48_async *s=cl48_async_create(&cfg);
    if (fault==NONE) {
        CHECK(s && audit.phase==STARTUP && cl48_async_bytes(s)==audit.bytes);
        audit.phase=PROCESS;
        float io[256*CHANNELS]={0};
        CHECK(cl48_async_pull(s,io,32)==CL48_ASYNC_PRIMING);
        CHECK(cl48_async_push(s,io,176)==176);
        CHECK(cl48_async_pull(s,io,128)==CL48_ASYNC_AUDIO);
        CHECK(cl48_async_status(s).helpers.dispatched==HELPERS);
        CHECK(cl48_async_pull(s,io,128)==CL48_ASYNC_UNDERRUN);
        CHECK(cl48_async_push(s,io,256)==256);
        CHECK(cl48_async_push(s,io,1)==0);
        CHECK(cl48_async_pull(s,io,128)==CL48_ASYNC_OVERRUN);
        cl48_async_reset(s);
        audit.phase=SHUTDOWN;
        cl48_async_destroy(s);
    } else CHECK(!s && audit.phase==SHUTDOWN);
    CHECK(audit.attempts==(fault==ALLOCATION ? index+1:2));
    CHECK(audit.freed==audit.attempts-(fault==ALLOCATION) && !audit.base[0] && !audit.base[1]);
    CHECK(audit.created==audit.joined && audit.initialized==audit.destroyed);
}

int main(void) {
    owner=pthread_self();
    alarm(30); /* watchdog for a stuck teardown or a worker that never runs */
    for (unsigned spin=0;spin<=1;spin++) {
        unsigned flags=spin ? CL48_SPIN : 0;
        trial(HELPERS,flags,CL48_HIFI,ALLOCATION,0);
        async_trial(flags,NONE,0);
        async_trial(flags,ALLOCATION,0);
        async_trial(flags,ALLOCATION,1);
        for (unsigned i=0;i<HELPERS;i++) {
            if (!spin) trial(HELPERS,flags,CL48_HIFI,SEMAPHORE,i);
            trial(HELPERS,flags,CL48_HIFI,THREAD,i);
            async_trial(flags,THREAD,i);
            if (!spin) async_trial(flags,SEMAPHORE,i);
        }
        for (int q=CL48_FAST;q<=CL48_LINEAR;q++) {
            if (!spin) trial(0,flags,(cl48_quality)q,NONE,0);
            trial(HELPERS,flags,(cl48_quality)q,NONE,0);
        }
    }
    alarm(0);
    puts("Verified allocation-free streaming, worker lifetimes and 11 fixed + 13 async startup failures");
    return 0;
}

#ifdef __APPLE__
#define malloc __wrap_malloc
#define calloc __wrap_calloc
#define realloc __wrap_realloc
#define aligned_alloc __wrap_aligned_alloc
#define posix_memalign __wrap_posix_memalign
#define free __wrap_free
#define bell_init(b) __wrap_sem_init(b,0,0)
#define bell_destroy __wrap_sem_destroy
#define pthread_create __wrap_pthread_create
#define pthread_join __wrap_pthread_join
#include "../src/cl48.c"
#endif
