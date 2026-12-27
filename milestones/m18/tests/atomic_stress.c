/* Three independent modes: ordinary object, audited ordinary object and
   test-only barriers inside the implementation. No wall-clock thresholds. */
#define _POSIX_C_SOURCE 200809L
#include "atomic_map.h"
#include "dispatch.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"atomic_stress.c:%d: %s\n",__LINE__,#x); abort(); } } while (0)

static pthread_barrier_t gate;
static size_t joined;
static _Thread_local size_t reads;
static _Thread_local bool reading;
static const size_t untouched = SIZE_MAX - 37;

static void meet(void)
{
    int rc = pthread_barrier_wait(&gate);
    CHECK(rc == 0 || rc == PTHREAD_BARRIER_SERIAL_THREAD);
}

static bool lookup(CMap *m, size_t key, size_t *out)
{
    CHECK(!reading);
    reading = true;
    bool hit = cm_get(m,key,out);
    reading = false;
    ++reads;
    return hit;
}

static void expect(CMap *m, size_t key, bool found, size_t value)
{
    size_t out = untouched;
    CHECK(lookup(m,key,&out) == found);
    CHECK(out == (found ? value : untouched));
}

#ifdef AUDIT
/* GNU ld rewrites calls from the compiled provider. The application makes
   no other direct allocation or mutex calls. Slots track allocation identity
   and requested bytes. No audit spinlock is taken on the lookup path. */
extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);
extern int __real_pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *);
extern int __real_pthread_mutex_destroy(pthread_mutex_t *);
extern int __real_pthread_mutex_lock(pthread_mutex_t *);
extern int __real_pthread_mutex_unlock(pthread_mutex_t *);
static _Thread_local size_t deny_alloc, deny_init;
static _Atomic size_t locks, unlocks;
static size_t inits, destroys, generations, maps, releases, live_bytes, rejected;
static atomic_flag book = ATOMIC_FLAG_INIT;
static struct Allocation { void *p; size_t bytes; } slots[4096];

static bool refuse(void)
{
    CHECK(!reading);
    if (deny_alloc && !--deny_alloc) {
        ++rejected;
        return true;
    }
    return false;
}

static void *record(void *p, size_t bytes, bool map)
{
    CHECK(p);
    while (atomic_flag_test_and_set(&book)) {}
    size_t i = 0;
    while (i < 4096 && slots[i].p)
        ++i;
    CHECK(i < 4096);
    slots[i] = (struct Allocation){p, map ? 0 : bytes};
    generations += !map;
    maps += map;
    if (!map)
        live_bytes += bytes;
    atomic_flag_clear(&book);
    return p;
}

void *__wrap_malloc(size_t n)
{
    return refuse() ? NULL : record(__real_malloc(n),n,false);
}

void *__wrap_calloc(size_t n,size_t k)
{
    return refuse() ? NULL : record(__real_calloc(n,k),n*k,false);
}

void *__wrap_aligned_alloc(size_t a,size_t n)
{
    return refuse() ? NULL : record(__real_aligned_alloc(a,n),n,true);
}

void __wrap_free(void *p)
{
    CHECK(!reading);
    if (p) {
        while (atomic_flag_test_and_set(&book)) {}
        size_t i = 0;
        while (i < 4096 && slots[i].p != p)
            ++i;
        CHECK(i < 4096 && live_bytes >= slots[i].bytes);
        live_bytes -= slots[i].bytes;
        slots[i] = (struct Allocation){0};
        ++releases;
        atomic_flag_clear(&book);
    }
    __real_free(p);
}

int __wrap_pthread_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a)
{
    CHECK(!reading);
    if (deny_init && !--deny_init)
        return 1;
    int rc = __real_pthread_mutex_init(m,a);
    inits += !rc;
    return rc;
}

int __wrap_pthread_mutex_destroy(pthread_mutex_t *m)
{
    CHECK(!reading);
    int rc = __real_pthread_mutex_destroy(m);
    destroys += !rc;
    return rc;
}

int __wrap_pthread_mutex_lock(pthread_mutex_t *m)
{
    CHECK(!reading);
    ++locks;
    return __real_pthread_mutex_lock(m);
}

int __wrap_pthread_mutex_unlock(pthread_mutex_t *m)
{
    CHECK(!reading);
    ++unlocks;
    return __real_pthread_mutex_unlock(m);
}

static void drained(void)
{
    CHECK(inits == destroys && maps + generations == releases);
    CHECK(live_bytes == 0 && locks == unlocks);
    for (size_t i = 0; i < 4096; ++i)
        CHECK(!slots[i].p);
}

static void faults(void)
{
    deny_alloc = 1;
    CHECK(!cm_create(4) && !deny_alloc);
    const size_t fail_at[] = {1,4,256};
    for (size_t i=0; i<3; ++i) {
        deny_init = fail_at[i];
        CHECK(!cm_create(256) && !deny_init);
        drained();
    }
    CMap *m = cm_create(1);
    CHECK(m);
    size_t used=0, cap=0;
    for (size_t epoch=0; epoch<10; ++epoch) {
        size_t prior=live_bytes;
        deny_alloc = 1;
        CHECK(!cm_put(m,used+1,used+10) && !deny_alloc);
        CHECK(live_bytes == prior);
        expect(m,used+1,false,0);
        for (size_t i=1; i<=used; ++i)
            expect(m,i,true,i+9);
        cap = cap ? 2*cap+1 : 15;
        while (used < cap/2) {
            ++used;
            CHECK(cm_put(m,used,used+9));
        }
        size_t current = 16 + 16*cap;
        CHECK(live_bytes == prior+current && live_bytes < 2*current);
    }
    CHECK(cm_collect(m) == 9 && live_bytes == 16 + 16*cap);
    CHECK(cm_collect(m) == 0);
    /* Inject failure on a resize within dispatch. The failed slot is
       recorded and the next slot retries on the same shard. */
    CMRequest q[]={{used+1,100,true},{used+1,44,false},{used+1,42,true},{used+1,55,false}};
    CMResult r[4];
    deny_alloc = 1;
    CMDecision d = cm_dispatch(m,q,r,4,1,2,(CMPolicy){4,50},false);
    CHECK(!deny_alloc && d.take == 4 && d.trigger == CM_FULL);
    CHECK(!r[0].ok && r[0].value==100 && !r[1].ok && r[1].value==44);
    CHECK(r[2].ok && r[2].value==42 && r[3].ok && r[3].value==42);
    CHECK(cm_collect(m) == 1 && live_bytes == 2*(16 + 16*cap));
    cm_destroy(m);
    drained();
}
#endif

/* Nonzero keys 14, 29, ... all hash to the last slot at capacity 15.
   Insertions therefore probe across zero. */
static size_t collide(size_t j) { return 14 + j*15; }

static void clusters(void)
{
    CHECK(cm_collect(NULL)==0);
    cm_destroy(NULL);
    CHECK(!cm_create(0) && !cm_create(3) && !cm_create(257));
    CMap *m = cm_create(1);
    CHECK(m && cm_collect(m)==0);
    expect(m,SIZE_MAX,false,0);
    CHECK(!cm_put(m,0,99));
    expect(m,0,false,0);
    for (size_t j=0; j<7; ++j) {
        size_t k=collide(j);
        expect(m,k,false,0);
        CHECK(cm_put(m,k,j));
        for (size_t i=0; i<=j; ++i)
            expect(m,collide(i),true,i);
    }
    CHECK(cm_put(m,collide(6),SIZE_MAX));
    CHECK(cm_collect(m)==0);
    expect(m,collide(7),false,0);
    CHECK(cm_put(m,SIZE_MAX,0));
    expect(m,collide(6),true,SIZE_MAX);
    CHECK(cm_collect(m)==1);
    expect(m,SIZE_MAX,true,0);
    cm_destroy(m);
}

enum { WRITERS=4, READERS=4, COUNT=2048, WIDTHS=9, STEP=256 };
typedef struct Work { CMap *map; size_t id, calls; } Work;
static size_t item(size_t writer,size_t j) { return 1+writer+(j-1)*WRITERS; }
static size_t stamp(size_t n) { return (n<<32) | ((~n)&UINT32_MAX); }

static void *worker(void *arg)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    Work *w=arg;
    size_t id=w->id;
    CMap *m=w->map;
    size_t last[WRITERS]={0};
    for (size_t i=1; i<=COUNT; ++i) {
        if ((i-1)%STEP==0)
            meet();
        if (id < WRITERS) {
            const size_t k=item(id,i);
            CHECK(cm_put(m,k,stamp(k)));
            CHECK(cm_put(m,SIZE_MAX-id,stamp(i)));
        } else {
            const size_t watched=(i+id)%WRITERS;
            size_t tag=0;
            CHECK(lookup(m,SIZE_MAX-watched,&tag));
            size_t progress=tag>>32;
            CHECK(progress>=last[watched] && progress<=COUNT && tag==stamp(progress));
            last[watched]=progress;
            /* Seeing the watermark orders every earlier insertion. */
            const size_t k=progress ? item(watched,progress) : 0;
            expect(m,k,progress!=0,stamp(k));
            size_t candidate=item(watched,i), v=untouched;
            const bool hit=lookup(m,candidate,&v);
            CHECK((hit || progress<i) && v==(hit ? stamp(candidate) : untouched));
            size_t later=untouched;
            const bool again=lookup(m,candidate,&later);
            CHECK((again || !hit) && later==(again ? stamp(candidate) : untouched));
            expect(m,WRITERS*COUNT+1+i,false,0);
        }
    }
    w->calls=reads;
    return NULL;
}

static size_t parallel(size_t width)
{
    CMap *m=cm_create(width);
    CHECK(m);
    for (size_t i=0; i<WRITERS; ++i)
        CHECK(cm_put(m,SIZE_MAX-i,stamp(0)));
    pthread_t th[WRITERS+READERS];
    Work jobs[WRITERS+READERS];
    CHECK(!pthread_barrier_init(&gate,NULL,WRITERS+READERS));
    for (size_t i=0; i<WRITERS+READERS; ++i) {
        jobs[i]=(Work){m,i,0};
        CHECK(!pthread_create(&th[i],NULL,worker,&jobs[i]));
    }
    for (size_t i=0; i<WRITERS+READERS; ++i) {
        CHECK(!pthread_join(th[i],NULL));
        ++joined;
        CHECK(jobs[i].calls==(i<WRITERS ? 0 : COUNT*5));
    }
    CHECK(!pthread_barrier_destroy(&gate));
    size_t retired=0, current_bytes=0, retained_bytes=0;
    for (size_t shard=0; shard<width; ++shard) {
        size_t used=WRITERS*COUNT/width;
        for (size_t i=0; i<WRITERS; ++i)
            used += (SIZE_MAX-i)%width==shard;
        size_t cap=15;
        while (cap/2<used) {
            ++retired;
            retained_bytes+=16+16*cap;
            cap=cap*2+1;
        }
        current_bytes+=16+16*cap;
    }
    CHECK(retained_bytes < current_bytes);
#ifdef AUDIT
    CHECK(live_bytes == current_bytes+retained_bytes);
#endif
    CHECK(cm_collect(m)==retired && !cm_collect(m));
#ifdef AUDIT
    CHECK(live_bytes == current_bytes);
#endif
    for (size_t i=1; i<=WRITERS*COUNT; ++i)
        expect(m,i,true,stamp(i));
    for (size_t i=0; i<WRITERS; ++i)
        expect(m,SIZE_MAX-i,true,stamp(COUNT));
    cm_destroy(m);
    return retired;
}

#ifdef CM_TEST_HOOKS
/* One paused operation, two rendezvous. The controller can only release
   the paused worker by completing all interfering operations first. */
typedef struct Pause {
    CMap *m;
    size_t key;
    unsigned at;
    bool found;
    size_t value;
} Pause;
static _Thread_local Pause *arm;
static size_t stops[6], serviced;

void cm_hook(unsigned event, size_t key)
{
    if (arm && arm->at==event && arm->key==key) {
        arm=NULL;
        ++stops[event];
        meet();
        meet();
    }
}

static void *pause_at(void *data)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    Pause *op=data;
    arm=op;
    if (op->at==1 || op->at==4) {
        expect(op->m,op->key,op->found,op->value);
    } else if (op->at==2) {
        CMRequest req[]={{14,321,true},{op->key,654,true},{14,987,true}};
        CMResult r[3];
        CHECK(cm_batch(op->m,req,r,3));
        CHECK(r[0].ok && r[1].ok && r[2].ok);
    } else {
        CHECK(cm_put(op->m,op->key,654));
    }
    CHECK(!arm);
    return NULL;
}

static void block_reader(unsigned event, bool hit)
{
    CMap *m=cm_create(1);
    CHECK(m);
    for (size_t j=0;j<7;++j)
        CHECK(cm_put(m,collide(j),j));
    Pause op={m,collide(hit ? 6 : 7),event,hit,777};
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,pause_at,&op));
    meet();
    /* Old generation sees the overwrite. Its copy is overwritten again
       after the first root swap. The new key never existed in the old table. */
    CHECK(cm_put(m,collide(6),777));
    for (size_t j=7;j<4096;++j)
        CHECK(cm_put(m,collide(j),j));
    CHECK(cm_put(m,collide(6),999));
    expect(m,collide(6),true,999);
    expect(m,collide(7),true,7);
    CHECK(live_bytes==32768*16-256);
    meet();
    CHECK(!pthread_join(t,NULL));
    CHECK(cm_collect(m)==10 && live_bytes==16384*16);
    cm_destroy(m);
    drained();
}

static void block_writer(unsigned event)
{
    CMap *m=cm_create(1);
    CHECK(m);
    size_t n=event==2 ? 6 : 7;
    for (size_t j=0;j<n;++j)
        CHECK(cm_put(m,collide(j),j));
    Pause op={m,collide(n),event,false,0};
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,pause_at,&op));
    meet();
    /* Writer still holds the shard mutex. Concurrent scalar reads can see
       the first batch operation before the remaining two operations commit. */
    for (size_t i=0;i<1024;++i) {
        expect(m,op.key,event==5,654);
        expect(m,14,true,event==2 ? 321 : 0);
        expect(m,collide(n-1),true,n-1);
        expect(m,collide(n+1),false,0);
        serviced+=4;
    }
    meet();
    CHECK(!pthread_join(t,NULL));
    expect(m,op.key,true,654);
    expect(m,14,true,event==2 ? 987 : 0);
    cm_destroy(m); /* Also exercise retiring the whole chain at destruction. */
    drained();
}

static void interleave(void)
{
    CHECK(!pthread_barrier_init(&gate,NULL,2));
    CMap *m=cm_create(1);
    CHECK(m);
    Pause op={m,5,1,false,0};
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,pause_at,&op));
    meet();
    CHECK(cm_put(m,5,88));
    expect(m,5,true,88);
    meet();
    CHECK(!pthread_join(t,NULL));
    cm_destroy(m);
    block_reader(1,true);
    block_reader(1,false);
    block_reader(4,true);
    block_writer(2);
    block_writer(3);
    block_writer(5);
    CHECK(!pthread_barrier_destroy(&gate));
    CHECK(stops[1]==3 && stops[2]==1 && stops[3]==1 && stops[4]==1 && stops[5]==1);
}
#endif

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    clusters();
    size_t retired=0;
    for (size_t w=0; w<WIDTHS; ++w)
        retired+=parallel((size_t)1<<w);
    printf("{\"widths\":%d,\"workers_joined\":%zu,\"concurrent_gets\":%d,"
           "\"concurrent_puts\":%d,\"collected_after_growth\":%zu",
           WIDTHS,joined,WIDTHS*READERS*COUNT*5,WIDTHS*WRITERS*COUNT*2,retired);
#ifdef AUDIT
    drained();
    faults();
#ifdef CM_TEST_HOOKS
    interleave();
    printf(",\"paused_readers\":4,\"paused_writers\":3,\"reads_while_locked\":%zu,"
           "\"swaps_per_delayed_generation\":10",serviced);
#endif
    drained();
    CHECK(rejected==12 && locks>0);
    printf(",\"audit\":{\"map_blocks\":%zu,\"generation_blocks\":%zu,\"released\":%zu,"
           "\"mutex_inits\":%zu,\"mutex_destroys\":%zu,\"locks\":%zu,\"unlocks\":%zu,"
           "\"allocation_denials\":%zu,\"init_denials\":3}",
           maps,generations,releases,inits,destroys,(size_t)locks,(size_t)unlocks,rejected);
#endif
    puts("}");
    return 0;
}
