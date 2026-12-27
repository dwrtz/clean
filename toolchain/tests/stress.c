/* Real calls against the object files. Optional linker wrappers inject failures,
   verify lock ownership and track resource identities. No scheduling assumptions
   are used to select which histories to retain. */
#define _POSIX_C_SOURCE 200809L
#include "cmap.h"
#include "table.h"
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(p) do { if (!(p)) { fprintf(stderr,"stress.c:%d: %s\n",__LINE__,#p); abort(); } } while (0)

enum { MAX_W = 8, N = 1024, HISTORIES = 128, THREADS = 3, OPS = 3, MAX_SHARDS = 256 };
static pthread_barrier_t gate;
static size_t started, joined;
static CMap *map;
static atomic_size_t calls;

static void meet(void)
{
    int ret = pthread_barrier_wait(&gate);
    CHECK(ret == 0 || ret == PTHREAD_BARRIER_SERIAL_THREAD);
}

static void together(size_t n, void *(*entry)(void *))
{
    CHECK(n > 0 && n <= MAX_W);
    pthread_t threads[MAX_W];
    size_t ids[MAX_W];
    CHECK(!pthread_barrier_init(&gate, NULL, (unsigned)n));
    for (size_t i=0; i<n; ++i) {
        ids[i] = i;
        CHECK(!pthread_create(&threads[i], NULL, entry, &ids[i]));
        ++started;
    }
    for (size_t i=0; i<n; ++i) {
        CHECK(!pthread_join(threads[i], NULL));
        ++joined;
    }
    CHECK(!pthread_barrier_destroy(&gate));
}

#ifdef AUDIT
extern void *__real_aligned_alloc(size_t, size_t);
extern void *__real_calloc(size_t, size_t);
extern void __real_free(void *);
extern int __real_pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *);
extern int __real_pthread_mutex_destroy(pthread_mutex_t *);
extern int __real_pthread_mutex_lock(pthread_mutex_t *);
extern int __real_pthread_mutex_unlock(pthread_mutex_t *);
extern bool __real_table_put(Table *, size_t, size_t);
extern bool __real_table_get(Table *, size_t, size_t *);

/* Single-map test. Membership of the mutex array changes only before any
   worker starts or after all workers exit. A lane records its current owner
   in TLS. The live block registry uses a separate lock only in this build. */
static void *storage;
static pthread_mutex_t *locks[MAX_SHARDS];
static size_t nlocks;
static _Thread_local pthread_mutex_t *held;
static _Thread_local size_t fail_calloc, tries;
static _Thread_local bool rendezvous;
static bool fail_map;
static size_t fail_init;
static size_t maps_ok, maps_freed, map_denials, init_ok, destroy_ok, init_denials;
static atomic_size_t denials[2], checked, grouped;
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static void *blocks[4*MAX_SHARDS];
static size_t live, allocations, releases;

void *__wrap_aligned_alloc(size_t alignment, size_t bytes)
{
    CHECK(!storage && !live && !nlocks && bytes && alignment && bytes % alignment == 0);
    if (fail_map) { ++map_denials; return NULL; }
    storage = __real_aligned_alloc(alignment,bytes);
    CHECK(storage && (uintptr_t)storage % alignment == 0);
    ++maps_ok;
    return storage;
}

int __wrap_pthread_mutex_init(pthread_mutex_t *p, const pthread_mutexattr_t *a)
{
    CHECK(storage && !held && nlocks < MAX_SHARDS);
    for (size_t i=0; i<nlocks; ++i) CHECK(locks[i] != p);
    if (fail_init == nlocks + 1) { ++init_denials; return EAGAIN; }
    int rc = __real_pthread_mutex_init(p,a);
    CHECK(rc == 0);
    locks[nlocks++] = p;
    ++init_ok;
    return 0;
}

int __wrap_pthread_mutex_destroy(pthread_mutex_t *p)
{
    CHECK(storage && !held && nlocks > 0 && started == joined);
    size_t i = 0;
    while (i < nlocks && locks[i] != p) ++i;
    CHECK(i < nlocks);
    CHECK(!__real_pthread_mutex_destroy(p));
    locks[i] = locks[--nlocks];
    ++destroy_ok;
    return 0;
}

int __wrap_pthread_mutex_lock(pthread_mutex_t *p)
{
    CHECK(!held && !__real_pthread_mutex_lock(p));
    held = p;
    return 0;
}

int __wrap_pthread_mutex_unlock(pthread_mutex_t *p)
{
    CHECK(held == p && !__real_pthread_mutex_unlock(p));
    held = NULL;
    return 0;
}

static void check_lock(size_t key)
{
    CHECK(held && nlocks && held == locks[key % nlocks]);
    atomic_fetch_add_explicit(&checked,1,memory_order_relaxed);
}

bool __wrap_table_put(Table *t, size_t key, size_t value)
{
    check_lock(key);
    return __real_table_put(t,key,value);
}

bool __wrap_table_get(Table *t, size_t key, size_t *out)
{
    check_lock(key);
    return __real_table_get(t,key,out);
}

void *__wrap_calloc(size_t n, size_t bytes)
{
    CHECK(storage && held && n && bytes == sizeof(size_t));
    ++tries;
    /* Only enabled on four distinct shards. Arrival at this barrier means
       four critical sections are simultaneously inside growth allocation. */
    if (rendezvous && tries == 1) {
        atomic_fetch_add_explicit(&grouped,1,memory_order_relaxed);
        meet();
    }
    if (tries == fail_calloc) {
        CHECK(tries <= 2);
        atomic_fetch_add_explicit(&denials[tries-1],1,memory_order_relaxed);
        return NULL;
    }
    void *p = __real_calloc(n,bytes);
    CHECK(p && !__real_pthread_mutex_lock(&registry));
    CHECK(live < 4*MAX_SHARDS);
    for (size_t i=0; i<live; ++i) CHECK(blocks[i] != p);
    blocks[live++] = p;
    ++allocations;
    CHECK(!__real_pthread_mutex_unlock(&registry));
    return p;
}

void __wrap_free(void *p)
{
    if (!p) { __real_free(NULL); return; }
    if (p == storage) {
        CHECK(!held && !live && !nlocks && started == joined);
        storage = NULL;
        ++maps_freed;
    } else {
        CHECK(!__real_pthread_mutex_lock(&registry));
        size_t i = 0;
        while (i < live && blocks[i] != p) ++i;
        CHECK(i < live);
        blocks[i] = blocks[--live];
        ++releases;
        CHECK(!__real_pthread_mutex_unlock(&registry));
    }
    __real_free(p);
}

static void drained(void)
{
    CHECK(!storage && !live && !nlocks && !held);
    CHECK(allocations == releases && maps_ok == maps_freed && init_ok == destroy_ok);
}
#endif

static void begin(size_t shards)
{
    map = cm_create(shards);
    CHECK(map);
#ifdef AUDIT
    CHECK(nlocks == shards);
#endif
}

static void end(void)
{
    CHECK(started == joined);
    cm_destroy(map);
    map = NULL;
#ifdef AUDIT
    drained();
#endif
}

static bool write_key(size_t k, size_t v)
{
    atomic_fetch_add_explicit(&calls,1,memory_order_relaxed);
    return cm_put(map,k,v);
}

static bool read_key(size_t k, size_t *v)
{
    atomic_fetch_add_explicit(&calls,1,memory_order_relaxed);
    return cm_get(map,k,v);
}

static void expect(size_t k, bool present, size_t expected)
{
    size_t out = SIZE_MAX-17;
    CHECK(read_key(k,&out) == present);
    CHECK(out == (present ? expected : SIZE_MAX-17));
}

static void edges(void)
{
    const size_t invalid[] = {0,3,6,255,257,512,SIZE_MAX};
    for (size_t i=0; i<sizeof invalid/sizeof invalid[0]; ++i) {
        CHECK(!cm_create(invalid[i]));
    }
    for (size_t s=1; s<=MAX_SHARDS; s*=2) {
        begin(s);
        CHECK(!write_key(0,77));
        expect(0,false,0);
        expect(SIZE_MAX,false,0);
        CHECK(write_key(SIZE_MAX,0));
        expect(SIZE_MAX,true,0);
        CHECK(write_key(SIZE_MAX,SIZE_MAX));
        expect(SIZE_MAX,true,SIZE_MAX);
        /* These keys all land at the last slot before and after the
           first rehash (capacities 15,31) and on the same shard. */
        for (size_t i=1; i<=15; ++i) CHECK(write_key(465*s*i-1,i));
        for (size_t i=1; i<=15; ++i) expect(465*s*i-1,true,i);
        end();
    }
}

/* One writer per ordinary key. A moving reader may see either the next
   writer's insertion or a miss. All eight writers also contend on one key. */
static void *mixed(void *arg)
{
    size_t id = *(size_t *)arg;
    meet();
    for (size_t j=0; j<N; ++j) {
        const size_t mine = j*MAX_W+id+1, peer = j*MAX_W+(id+1)%MAX_W+1;
        CHECK(write_key(mine,mine+13));
        expect(mine,true,mine+13);
        size_t out = 0;
        bool found = read_key(peer,&out);
        CHECK(out == (found ? peer+13 : 0));
        CHECK(write_key(SIZE_MAX,id));
        CHECK(read_key(SIZE_MAX,&out) && out < MAX_W);
    }
    meet();
    for (size_t j=0; j<N; ++j) {
        const size_t mine = j*MAX_W+id+1;
        CHECK(write_key(mine,SIZE_MAX-mine));
        expect(mine,true,SIZE_MAX-mine);
    }
    return NULL;
}

static void workloads(void)
{
    const size_t widths[] = {1,4,16,256};
    for (size_t i=0; i<sizeof widths/sizeof widths[0]; ++i) {
        begin(widths[i]);
        together(MAX_W,mixed);
        for (size_t k=1; k<=N*MAX_W; ++k) expect(k,true,SIZE_MAX-k);
        end();
    }
}

#ifdef AUDIT
/* Grow from 7 to 8 entries per shard. Force both failure paths on each
   shard before retry, alternating the order among adjacent shards. */
static void *grow(void *arg)
{
    size_t id = *(size_t *)arg;
    size_t k = id+1+4*7;
    for (size_t i=0; i<2; ++i) {
        fail_calloc = 1+(i+id)%2;
        tries = 0;
        rendezvous = true;
        CHECK(!write_key(k,k+3));
        CHECK(tries == fail_calloc);
        rendezvous = false;
        fail_calloc = 0;
        expect(k,false,0);
        for (size_t j=0; j<7; ++j) {
            size_t old = id+1+4*j;
            expect(old,true,old+3);
        }
        meet();
    }
    tries = 0;
    rendezvous = true;
    CHECK(write_key(k,k+3));
    CHECK(tries == 2);
    rendezvous = false;
    return NULL;
}

static void failures(void)
{
    fail_map = true;
    CHECK(!cm_create(MAX_SHARDS));
    fail_map = false;
    drained();
    for (fail_init=1; fail_init<=MAX_SHARDS; ++fail_init) {
        CHECK(!cm_create(MAX_SHARDS));
        drained();
    }
    fail_init = 0;
    CHECK(init_denials == MAX_SHARDS && map_denials == 1);
    begin(4);
    for (size_t k=1; k<=28; ++k) CHECK(write_key(k,k+3));
    together(4,grow);
    CHECK(denials[0] == 4 && denials[1] == 4 && grouped == 12);
    for (size_t k=1; k<=32; ++k) expect(k,true,k+3);
    end();
}
#endif

/* The timestamps use the sequentially consistent modification order of one
   atomic. Schedule changes, delays and barriers occur outside these markers.
   Python sees every operation, including the final quiescent observations. */
typedef struct {
    size_t start, end, put, key, input, ok, out;
} Op;
static atomic_size_t tick, ready[OPS];
static Op ops[THREADS*OPS+3];
static size_t seed;
static const size_t keys[] = {1,5,2};

static void capture(Op *op)
{
    op->out = op->input;
    op->start = atomic_fetch_add(&tick,1);
    op->ok = op->put ? cm_put(map,op->key,op->input) : cm_get(map,op->key,&op->out);
    op->end = atomic_fetch_add(&tick,1);
    atomic_fetch_add_explicit(&calls,1,memory_order_relaxed);
}

static void *history_actor(void *arg)
{
    size_t id = *(size_t *)arg;
    for (size_t j=0; j<OPS; ++j) {
        const size_t index = id*OPS + j;
        size_t k = (seed >> (j+2)) % 3;
        if (j != 0) k = (k+id+(seed % 2)*j)%3;
        ops[index] = (Op){.put=((j+id+seed)%3!=1), .key=keys[k], .input=100+seed*10+index};
    }
    meet();
    for (size_t j=0; j<OPS; ++j) {
        /* A short spin after all actors reach the wakeup barrier reduces
           skew. Race the first operation, and every step in half the batches. */
        if (!j || (seed & 2)) {
            atomic_fetch_add(&ready[j],1);
            for (unsigned spins=0; atomic_load(&ready[j]) != THREADS; ++spins)
                if (spins % 4096 == 4095) sched_yield();
        } else if ((id+j+seed)%4==0) sched_yield();
        capture(&ops[id*OPS+j]);
    }
    return NULL;
}

static void histories(void)
{
    for (seed=0; seed<HISTORIES; ++seed) {
        size_t width = (size_t)1 << (seed%4);
        begin(width);
        /* Odd batches arrange that the first insert into each shard must
           grow an existing table. These setup keys are never in the trace. */
        if (seed & 1)
            for (size_t i=0; i<7*width; ++i) CHECK(write_key(i+1000,i));
        atomic_store(&tick,0);
        for (size_t j=0; j<OPS; ++j) atomic_store(&ready[j],0);
        together(THREADS,history_actor);
        for (size_t i=0; i<3; ++i) {
            Op *op = &ops[THREADS*OPS+i];
            *op = (Op){.key=keys[i],.input=SIZE_MAX};
            capture(op);
        }
        printf("%s[%zu,[",seed?",":"",width);
        for (size_t i=0; i<sizeof ops/sizeof ops[0]; ++i) {
            Op x = ops[i];
            printf("%s[%zu,%zu,%zu,%zu,%zu,%zu,%zu]",i?",":"",
                x.start,x.end,x.put,x.key,x.input,x.ok,x.out);
        }
        printf("]]");
        end();
    }
}

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    cm_destroy(NULL);
    edges();
    workloads();
    printf("{\"histories\":[");
    histories();
    printf("],\"ordinary\":{\"calls\":%zu,\"threads\":%zu,\"joined\":%zu}",
           atomic_load(&calls),started,joined);
#ifdef AUDIT
    failures();
    printf(",\"audit\":{\"calls\":%zu,\"threads\":%zu,\"joined\":%zu,"
           "\"blocks\":%zu,\"freed\":%zu,\"maps\":%zu,\"map_frees\":%zu,"
           "\"mutexes\":%zu,\"destroyed\":%zu,\"locks_checked\":%zu,"
           "\"allocation_denials\":%zu,\"mutex_denials\":%zu,"
           "\"first_denials\":%zu,\"second_denials\":%zu,"
           "\"simultaneous_growth_groups\":%zu,\"group_width\":4}",
           atomic_load(&calls),started,joined,allocations,releases,maps_ok,maps_freed,
           init_ok,destroy_ok,atomic_load(&checked),map_denials,init_denials,
           atomic_load(&denials[0]),atomic_load(&denials[1]),atomic_load(&grouped)/4);
    CHECK(atomic_load(&calls) == atomic_load(&checked));
#endif
    printf("}\n");
    return 0;
}
