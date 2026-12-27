/* Real calls against the object files. Optional linker wrappers inject failures,
   verify lock ownership and track resource identities. No scheduling assumptions
   are used to select which histories to retain. */
#define _POSIX_C_SOURCE 200809L
#include "batch.h"
#include "table.h"
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(p) do { if (!(p)) { fprintf(stderr,"batch_stress.c:%d: %s\n",__LINE__,#p); abort(); } } while (0)

enum { MAX_W = 8, N = 128, HISTORIES = 128, THREADS = 3, OPS = 2, MAX_SHARDS = 256 };
static pthread_barrier_t gate;
static size_t started, joined;
static CMap *map;
static atomic_size_t calls, items, groups;
static size_t width;
static _Thread_local size_t expected[64], count_expected, position;
static _Thread_local const CMRequest *input_requests;
static atomic_size_t tick;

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
static atomic_size_t lock_count, unlock_count;
static size_t maps_ok, maps_freed, init_ok, destroy_ok;
static atomic_size_t denials[2], checked, grouped;
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static void *blocks[4*MAX_SHARDS];
static size_t live, allocations, releases;

void *__wrap_aligned_alloc(size_t alignment, size_t bytes)
{
    CHECK(!storage && !live && !nlocks && bytes && alignment && bytes % alignment == 0);
    storage = __real_aligned_alloc(alignment,bytes);
    CHECK(storage && (uintptr_t)storage % alignment == 0);
    ++maps_ok;
    return storage;
}

int __wrap_pthread_mutex_init(pthread_mutex_t *p, const pthread_mutexattr_t *a)
{
    CHECK(storage && !held && nlocks < MAX_SHARDS);
    for (size_t i=0; i<nlocks; ++i) CHECK(locks[i] != p);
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
    CHECK(!held && position < count_expected && p == locks[input_requests[expected[position]].key%nlocks]);
    CHECK(!__real_pthread_mutex_lock(p));
    atomic_fetch_add(&lock_count,1);
    held = p;
    return 0;
}

int __wrap_pthread_mutex_unlock(pthread_mutex_t *p)
{
    CHECK(position && (position == count_expected || p != locks[input_requests[expected[position]].key%nlocks]));
    CHECK(held == p && !__real_pthread_mutex_unlock(p));
    atomic_fetch_add(&unlock_count,1);
    held = NULL;
    return 0;
}

static void check_lock(size_t key, bool put, size_t value)
{
    CHECK(held && nlocks && held == locks[key % nlocks] && position < count_expected);
    CMRequest req = input_requests[expected[position++]];
    CHECK(req.put == put && req.key == key && req.value == value);
    atomic_fetch_add_explicit(&checked,1,memory_order_relaxed);
}

bool __wrap_table_put(Table *t, size_t key, size_t value)
{
    check_lock(key,true,value);
    return __real_table_put(t,key,value);
}

bool __wrap_table_get(Table *t, size_t key, size_t *out)
{
    check_lock(key,false,*out);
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
        CHECK(tries <= 4);
        atomic_fetch_add_explicit(&denials[(tries-1)%2],1,memory_order_relaxed);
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
    width = shards;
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

/* Scan keys by shard independently of the production grouping algorithm. */
typedef struct {
    size_t start, stop, count;
    CMRequest req[64];
    CMResult res[64];
} Batch;

static void execute(Batch *b, bool capture)
{
    CMRequest saved[64];
    CHECK(b->count <= 64);
    memcpy(saved,b->req,sizeof saved);
    size_t touched = 0;
    input_requests = b->req;
    position = count_expected = 0;
    for (size_t shard=0; shard<width; ++shard) {
        size_t base=count_expected;
        for (size_t i=0; i<b->count; ++i)
            if (b->req[i].key % width == shard)
                expected[count_expected++] = i;
        touched += count_expected > base;
    }
    for (size_t i=0; i<64; ++i)
        b->res[i]=(CMResult){SIZE_MAX-i,true};
    if (capture) b->start=atomic_fetch_add(&tick,1);
    CHECK(cm_batch(map,b->req,b->res,b->count));
    if (capture) b->stop=atomic_fetch_add(&tick,1);
#ifdef AUDIT
    CHECK(!held && position == b->count);
#endif
    for (size_t i=b->count; i<64; ++i)
        CHECK(b->res[i].value==SIZE_MAX-i && b->res[i].ok);
    CHECK(!memcmp(saved,b->req,sizeof saved));
    input_requests=NULL;
    count_expected=0;
    atomic_fetch_add(&calls,1);
    atomic_fetch_add(&items,b->count);
    atomic_fetch_add(&groups,touched);
}

static void expect(CMResult r, bool ok, size_t val)
{
    CHECK(r.ok == ok && r.value == val);
}

static void read_key(size_t key, bool present, size_t val)
{
    Batch b={.count=1,.req={{key,SIZE_MAX,false}}};
    execute(&b,false);
    expect(b.res[0],present,present ? val : SIZE_MAX);
}

static void edges(void)
{
    for (size_t s=1; s<=MAX_SHARDS; s*=2) {
        begin(s);
        CMResult r={33,true};
        CMRequest q={1,44,true};
        CHECK(cm_batch(map,NULL,NULL,0));
        CHECK(cm_batch(NULL,NULL,NULL,0));
        CHECK(!cm_batch(NULL,&q,&r,1));
        CHECK(!cm_batch(map,NULL,&r,1));
        CHECK(!cm_batch(map,&q,NULL,1));
        CHECK(!cm_batch(map,&q,&r,65));
        CHECK(!cm_batch(map,&q,&r,SIZE_MAX));
        expect(r,true,33);
        read_key(1,false,0);
        /* Dictionary model indexed by a fixed universe, plus SIZE_MAX.
           Include keys that collide at capacities 15 and 31. */
        size_t keys[67],values[67]={0};
        bool present[67]={0};
        for (size_t j=0; j<=64; ++j) keys[j]=j;
        keys[65]=SIZE_MAX;
        keys[66]=465*s-1;
        for (size_t n=0; n<=64; ++n) {
            Batch b={.count=n};
            CMResult answers[64];
            for (size_t i=0; i<n; ++i) {
                size_t id=(n*17+66-i)%67;
                if (i%8<3) id=(n+2)%67;
                if (i==3) id=0;
                if (i==4) id=65;
                bool put=(i%3==0 || i%8==0);
                size_t payload=i==0 ? 0 : (i==2 ? SIZE_MAX : n*1000+i);
                b.req[i]=(CMRequest){keys[id],payload,put};
                if (put && id) {
                    values[id]=payload;
                    present[id]=true;
                }
                answers[i]=(CMResult){(put || !present[id]) ? payload : values[id],present[id]};
            }
            execute(&b,false);
            for (size_t i=0; i<n; ++i) expect(b.res[i],answers[i].ok,answers[i].value);
        }
        for (size_t i=0; i<67; ++i) read_key(keys[i],present[i],values[i]);
        /* One full batch in reverse shard order. */
        Batch all={.count=64};
        for (size_t j=0; j<64; ++j) all.req[j]=(CMRequest){s+64-j,SIZE_MAX-j,true};
        execute(&all,false);
        for (size_t j=0; j<64; ++j) expect(all.res[j],true,SIZE_MAX-j);
        end();
    }
}

/* A put and read on the same key in one group may never be separated by
   a competing overwrite, even on the contended key. */
static void *mixed(void *arg)
{
    size_t id=*(size_t *)arg;
    meet();
    for (size_t j=0; j<N; ++j) {
        Batch b={.count=64};
        for (size_t p=0; p<32; ++p) {
            size_t k=p ? (j*MAX_W+id)*31+p : SIZE_MAX;
            size_t v=(j*MAX_W+id)*32+p;
            b.req[p]=(CMRequest){k,v,true};
            b.req[p+32]=(CMRequest){k,SIZE_MAX-v,false};
        }
        execute(&b,false);
        for(size_t p=0; p<64; ++p)
            expect(b.res[p],true,b.req[p%32].value);
    }
    return NULL;
}

static void workloads(void)
{
    const size_t widths[]={1,4,16,256};
    for (size_t i=0; i<sizeof widths/sizeof *widths; ++i) {
        begin(widths[i]);
        together(MAX_W,mixed);
        for (size_t j=0; j<MAX_W*N; ++j) {
            Batch b={.count=31};
            for (size_t p=1; p<=31; ++p) b.req[p-1]=(CMRequest){j*31+p,0,false};
            execute(&b,false);
            for (size_t p=1; p<=31; ++p) expect(b.res[p-1],true,j*32+p);
        }
        end();
    }
}

#ifdef AUDIT
static void *grow(void *arg)
{
    size_t id=*(size_t *)arg;
    size_t k=1+id+28, old=k-4;
    for (size_t i=0; i<2; ++i) {
        fail_calloc = 1+(i+id)%2;
        tries=0;
        rendezvous=true;
        Batch b={.count=5,.req={{old,i,true},{k,9,true},{k,80,false},
                                {old,0,false},{k,10,true}}};
        execute(&b,false);
        rendezvous=false;
        CHECK(tries==fail_calloc+2);
        fail_calloc=0;
        expect(b.res[0],true,i);
        expect(b.res[1],false,9);
        expect(b.res[2],false,80);
        expect(b.res[3],true,i);
        expect(b.res[4],true,10);
        read_key(k,true,10);
        read_key(old,true,i);
        /* Advance to half-full at the next capacity. */
        for(size_t j=1; j<=7; ++j) {
            Batch one={.count=1,.req={{k+4*j,j,true}}};
            execute(&one,false);
            expect(one.res[0],true,j);
        }
        old=k+28;
        k+=32;
        meet();
    }
    return NULL;
}

static void failures(void)
{
    begin(4);
    Batch b={.count=28};
    for (size_t i=0; i<28; ++i) b.req[i]=(CMRequest){i+1,i+2,true};
    execute(&b,false);
    together(4,grow);
    CHECK(denials[0]==4 && denials[1]==4 && grouped==8);
    end();
    /* Failed insert must not undo earlier work or skip a later group. */
    for(size_t failure=1;failure<=2;++failure) {
        begin(4);
        Batch q={.count=7,.req={{2,19,true},{1,27,true},{4,11,true},
                      {4,7,false},{1,8,false},{2,9,false},{9,0,true}}};
        tries=0;
        fail_calloc=2+failure;
        execute(&q,false);
        fail_calloc=0;
        expect(q.res[0],true,19);
        expect(q.res[1],false,27);
        expect(q.res[2],true,11);
        expect(q.res[3],true,11);
        expect(q.res[4],false,8);
        expect(q.res[5],true,19);
        expect(q.res[6],true,0);
        read_key(1,false,0);
        read_key(2,true,19);
        read_key(4,true,11);
        read_key(9,true,0);
        end();
    }
}
#endif

/* Six bounded calls, two per client, followed by one quiescent read batch.
   Each call has one observed invocation and return, irrespective of how many
   shard locks it touches. No linearization point is recorded by the C code. */
enum { LAST = OPS*THREADS };
static Batch logbook[LAST+1];
static size_t seed;
static const size_t keys[] = {1,5,2};
static atomic_size_t ready[OPS];

static void *actor(void *arg)
{
    const size_t id=*(size_t *)arg;
    for (size_t j=0; j<OPS; ++j) {
        size_t index=OPS*id+j;
        Batch *b=&logbook[index];
        b->count=5;
        const size_t a=(seed+index)%3, z=(a+1)%3;
        const size_t pattern[]={a,z,a,(z+1)%3,z};
        for(size_t i=0;i<5;++i)
            b->req[i]=(CMRequest){keys[pattern[i]],1000+seed*100+index*5+i,
                                 i==1 || (i==0 && (index+seed)%3!=0) ||
                                 (i==3 && (id+seed+j)%2==0)};
    }
    meet();
    for(size_t j=0;j<OPS;++j) {
        if (!j || seed%2) {
            atomic_fetch_add(&ready[j],1);
            while (atomic_load(&ready[j]) != THREADS) sched_yield();
        }
        execute(&logbook[OPS*id+j],true);
    }
    return NULL;
}

static void histories(void)
{
    for(seed=0;seed<HISTORIES;++seed) {
        begin((size_t)1 << (seed%4));
        atomic_store(&tick,0);
        for(size_t j=0;j<OPS;++j) atomic_store(&ready[j],0);
        together(THREADS,actor);
        Batch *final=&logbook[LAST];
        final->count=3;
        for(size_t j=0;j<3;++j) final->req[j]=(CMRequest){keys[j],SIZE_MAX,false};
        execute(final,true);
        printf("%s[%zu,[",seed?",":"",width);
        for(size_t i=0;i<=LAST;++i) {
            Batch *b=&logbook[i];
            printf("%s[%zu,%zu,[",i?",":"",b->start,b->stop);
            for(size_t j=0;j<b->count;++j) {
                CMRequest q=b->req[j];
                CMResult r=b->res[j];
                printf("%s[%d,%zu,%zu,%d,%zu]",j?",":"",q.put,q.key,q.value,r.ok,r.value);
            }
            printf("]]");
        }
        printf("]]");
        end();
    }
}

static void counters(void)
{
    printf("\"batches\":%zu,\"items\":%zu,\"groups\":%zu,\"threads\":%zu,\"joined\":%zu",
           atomic_load(&calls),atomic_load(&items),atomic_load(&groups),started,joined);
}

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    edges();
    workloads();
    printf("{\"histories\":[");
    histories();
    printf("],\"ordinary\":{");
    counters();
    printf("}");
#ifdef AUDIT
    CHECK(atomic_load(&groups) == atomic_load(&lock_count));
    failures();
    printf(",\"audit\":{");
    counters();
    printf(",\"blocks\":%zu,\"freed\":%zu,\"maps\":%zu,\"map_frees\":%zu,"
           "\"mutexes\":%zu,\"destroyed\":%zu,\"locks\":%zu,\"unlocks\":%zu,"
           "\"items_checked\":%zu,\"first_denials\":%zu,\"second_denials\":%zu,"
           "\"simultaneous_growth_rounds\":%zu,\"group_width\":4}",
           allocations,releases,maps_ok,maps_freed,init_ok,destroy_ok,
           atomic_load(&lock_count),atomic_load(&unlock_count),atomic_load(&checked),
           atomic_load(&denials[0]),atomic_load(&denials[1]),atomic_load(&grouped)/4);
    CHECK(atomic_load(&lock_count) == atomic_load(&groups));
    CHECK(atomic_load(&unlock_count) == atomic_load(&groups));
    CHECK(atomic_load(&checked) == atomic_load(&items));
#endif
    puts("}");
    return 0;
}
