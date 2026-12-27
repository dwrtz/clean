/* Exercise the release object directly, then with allocator/lock interposition,
   then with extra, test-only synchronization points. No sleeps or time limits
   stand in for a particular interleaving. */
#define _POSIX_C_SOURCE 200809L
#include "epoch_map.h"
#include "dispatch.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"epoch_stress.c:%d: %s\n",__LINE__,#x); abort(); } } while (0)
enum { SLOTS = 256 };
static const size_t sentinel = SIZE_MAX-19;
static _Thread_local bool in_read, allow_fallback;

static void meet(pthread_barrier_t *gate)
{
    int rc = pthread_barrier_wait(gate);
    CHECK(!rc || rc == PTHREAD_BARRIER_SERIAL_THREAD);
}

static CMGuard *pin(CMap *m)
{
    CHECK(!in_read);
    in_read=true;
    CMGuard *g=cm_pin(m);
    in_read=false;
    return g;
}

static void leave(CMGuard *g)
{
    CHECK(!in_read);
    in_read=true;
    cm_unpin(g);
    in_read=false;
}

static bool probe(CMap *m, CMGuard *g, size_t k, size_t *out)
{
    CHECK(!in_read);
    in_read=true;
    bool ok=g ? cm_lookup(g,k,out) : cm_get(m,k,out);
    in_read=false;
    return ok;
}

static void expect(CMap *m, CMGuard *g, size_t k, bool hit, size_t v)
{
    size_t out=sentinel;
    CHECK(probe(m,g,k,&out)==hit);
    CHECK(out==(hit ? v : sentinel));
}

#ifdef AUDIT
/* GNU ld interposes explicit provider calls. Exclude allocator bookkeeping
   and sanitizer/runtime internals. Match every requested block by address
   before calling real free so a reused address receives a new identity. */
extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);
extern int __real_pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *);
extern int __real_pthread_mutex_destroy(pthread_mutex_t *);
extern int __real_pthread_mutex_lock(pthread_mutex_t *);
extern int __real_pthread_mutex_unlock(pthread_mutex_t *);

static struct Record {void *p; size_t n;} records[4096];
static atomic_flag book=ATOMIC_FLAG_INIT;
static size_t generations,maps,releases,denials,bytes,inits,destroys,total;
static _Thread_local size_t fail_alloc,fail_init;
static _Atomic size_t locks,unlocks,slow;

static size_t table(size_t cap) { return 24 + 16*cap; }
static size_t overhead(size_t width) { return 128 + 64*SLOTS + 128*width; }
#define CHECK_BYTES(n) CHECK(bytes==(n))

static bool deny(void)
{
    CHECK(!in_read);
    if (fail_alloc && !--fail_alloc) {
        ++denials;
        return true;
    }
    return false;
}

static void *record(void *p,size_t n,bool map)
{
    CHECK(p);
    while (atomic_flag_test_and_set(&book)) {}
    size_t i=0;
    while (i<4096 && records[i].p)
        ++i;
    CHECK(i<4096);
    records[i]=(struct Record){p,n};
    bytes+=n;
    total+=n;
    maps+=map;
    generations+=!map;
    atomic_flag_clear(&book);
    return p;
}

void *__wrap_malloc(size_t n)
{
    return deny() ? NULL : record(__real_malloc(n),n,false);
}
void *__wrap_calloc(size_t n,size_t k)
{
    return deny() ? NULL : record(__real_calloc(n,k),n*k,false);
}
void *__wrap_aligned_alloc(size_t a,size_t n)
{
    return deny() ? NULL : record(__real_aligned_alloc(a,n),n,true);
}
void __wrap_free(void *p)
{
    CHECK(!in_read);
    if (p) {
        while (atomic_flag_test_and_set(&book)) {}
        size_t i=0;
        while (i<4096 && records[i].p!=p)
            ++i;
        CHECK(i<4096 && bytes>=records[i].n);
        bytes-=records[i].n;
        records[i]=(struct Record){0};
        ++releases;
        atomic_flag_clear(&book);
    }
    __real_free(p);
}

int __wrap_pthread_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a)
{
    CHECK(!in_read);
    if (fail_init && !--fail_init)
        return 1;
    int rc=__real_pthread_mutex_init(m,a);
    inits+=!rc;
    return rc;
}
int __wrap_pthread_mutex_destroy(pthread_mutex_t *m)
{
    CHECK(!in_read);
    int rc=__real_pthread_mutex_destroy(m);
    destroys+=!rc;
    return rc;
}
int __wrap_pthread_mutex_lock(pthread_mutex_t *m)
{
    CHECK(!in_read || allow_fallback);
    slow+=in_read;
    ++locks;
    return __real_pthread_mutex_lock(m);
}
int __wrap_pthread_mutex_unlock(pthread_mutex_t *m)
{
    CHECK(!in_read || allow_fallback);
    ++unlocks;
    return __real_pthread_mutex_unlock(m);
}

static void drained(void)
{
    CHECK(inits==destroys && maps+generations==releases);
    CHECK(!bytes && locks==unlocks);
    for (size_t i=0;i<4096;++i)
        CHECK(!records[i].p);
}

static void faults(void)
{
    fail_alloc=1;
    CHECK(!cm_create(1) && !fail_alloc);
    for (size_t i=1;i<=SLOTS;i*=2) {
        fail_init=i;
        CHECK(!cm_create(SLOTS) && !fail_init);
        drained();
    }

    CMap *m=cm_create(1);
    CHECK(m);
    CHECK_BYTES(overhead(1));
    size_t cap=0, used=0;
    for (size_t j=0;j<10;++j) {
        CMGuard *g=pin(m);
        CHECK(g);
        size_t prior=bytes;
        fail_alloc=1;
        CHECK(!cm_put(m,used+1,33) && !fail_alloc);
        CHECK_BYTES(prior);
        expect(m,g,used+1,false,0);
        for (size_t i=1;i<=used;++i)
            expect(m,g,i,true,i+29);
        CHECK(!cm_collect(m));

        /* A failed resize in a batch doesn't prevent a later retry. */
        CMRequest q[]={{used+1,22,true},{used+1,33,false},{used+1,used+30,true},{used+1,11,false}};
        CMResult r[4];
        fail_alloc=1;
        CMDecision d=cm_dispatch(m,q,r,4,1,2,(CMPolicy){4,50},false);
        CHECK(!fail_alloc && d.take==4 && d.trigger==CM_FULL);
        CHECK(!r[0].ok && r[0].value==22 && !r[1].ok && r[1].value==33);
        CHECK(r[2].ok && r[3].ok && r[2].value==used+30 && r[3].value==used+30);
        ++used;
        cap=cap ? 2*cap+1 : 15;
        CHECK_BYTES(prior+table(cap));
        CHECK(!cm_collect(m));
        expect(m,g,used,true,used+29);
        leave(g);
        CHECK(cm_collect(m)==(j!=0) && !cm_collect(m));
        CHECK_BYTES(overhead(1)+table(cap));
        while (used<cap/2) {
            ++used;
            CHECK(cm_put(m,used,used+29));
        }
    }
    cm_destroy(m);
    drained();
}
#else
#define CHECK_BYTES(n) ((void)0)
#define drained() ((void)0)
#endif

/* The oldest guard blocks retirement. Fill the registry with newer guards,
   force the scalar slow path, then reuse the oldest slot before collecting. */
static void saturation(void)
{
    size_t word=sentinel;
    CHECK(!pin(NULL) && !cm_lookup(NULL,7,&word) && word==sentinel);
    leave(NULL);
    CHECK(!cm_collect(NULL));
    cm_destroy(NULL);
    CHECK(!cm_create(0) && !cm_create(3) && !cm_create(257));
    CMap *m=cm_create(1);
    CHECK(m && !cm_collect(m) && !cm_put(m,0,19));
    CMGuard *g[SLOTS];
    g[0]=pin(m);
    CHECK(g[0]);
    expect(m,g[0],0,false,0);
    expect(m,g[0],SIZE_MAX,false,0);
    for (size_t i=1;i<=8;++i)
        CHECK(cm_put(m,i,77+i));
    CHECK(cm_put(m,SIZE_MAX,0));
    for (size_t i=1;i<SLOTS;++i) {
        g[i]=pin(m);
        CHECK(g[i]);
        for (size_t j=0;j<i;++j)
            CHECK(g[i]!=g[j]);
    }
    CHECK(!pin(m));
    allow_fallback=true;
    expect(m,NULL,5,true,82);
    expect(m,NULL,17,false,0);
    allow_fallback=false;
#ifdef AUDIT
    CHECK(slow==2);
#endif
    CHECK(!cm_collect(m));
    CHECK_BYTES(overhead(1)+table(15)+table(31));
    for (size_t j=0;j<64;++j) {
        CMGuard *old=g[0];
        leave(old);
        g[0]=pin(m);
        CHECK(g[0] && g[0]==old && !pin(m));
        CHECK(cm_collect(m)==(j==0));
        expect(m,g[0],SIZE_MAX,true,0);
    }
    CHECK_BYTES(overhead(1)+table(31));
    for (size_t i=0;i<SLOTS;++i) {
        expect(m,g[i],8,true,85);
        leave(g[i]);
    }
    CHECK(!cm_collect(m));
    cm_destroy(m);
    drained();
}

/* Multiple retirement epochs in one chain. Free a strict suffix, preserve
   all newer generations and keep guarding the next growth. */
static void staggered(void)
{
    CMap *m=cm_create(1);
    CHECK(m);
    CMGuard *g[11];
    for (size_t i=1;i<=8192;++i) {
        CHECK(cm_put(m,i,i));
        for (size_t j=0;j<11;++j)
            if (i==((size_t)4<<j)) {
                g[j]=pin(m);
                CHECK(g[j]);
            }
    }
    CHECK(!cm_collect(m));
    for (size_t i=1;i<11;i+=2)
        leave(g[i]);
    CHECK(!cm_collect(m));
    for (size_t i=0;i<10;i+=2) {
        leave(g[i]);
        CHECK(cm_collect(m)==2 && !cm_collect(m));
        expect(m,g[10],8192,true,8192);
    }
    CHECK_BYTES(overhead(1)+table(16383)+table(32767));
    leave(g[10]);
    cm_destroy(m); /* Uncollected as well as active generations. */
    drained();
}

enum { WRITERS=4, READERS=4, COLLECTORS=2, WORKERS=WRITERS+READERS+COLLECTORS,
       STEP=128, ROUNDS=16, COUNT=STEP*ROUNDS, WIDTHS=9 };
typedef struct { CMap *m; size_t id,freed,reads,writes,passes; } Job;
static pthread_barrier_t race;
static size_t item(size_t id,size_t i) { return 1+id+WRITERS*(i-1); }
static size_t stamp(size_t n) { return (n<<32) | ((~n)&UINT32_MAX); }

/* Maintain at least one continuous guard across the entire run, including
   every collector pass. Each handoff acquires the next guard first. The
   collectors can free previous generations even without a quiet interval.
   Other readers mix long pins and ordinary scalar calls. */
static void *worker(void *arg)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    Job *j=arg;
    size_t id=j->id, last[WRITERS]={0};
    CMap *m=j->m;
    CMGuard *anchor=NULL;
    for (size_t r=0;r<=ROUNDS;++r) {
        if (id==WRITERS) {
            CMGuard *next=pin(m);
            CHECK(next);
            leave(anchor);
            anchor=next;
        }
        meet(&race);
        if (id>=WRITERS+READERS) {
            for (size_t i=0;i<2;++i) {
                j->freed+=cm_collect(m);
                ++j->passes;
            }
        } else if (r<ROUNDS) {
            CMGuard *g=anchor;
            if (id==WRITERS+1) {
                g=pin(m);
                CHECK(g);
            }
            for (size_t i=STEP*r+1;i<=STEP*(r+1);++i) {
                if (id<WRITERS) {
                    size_t k=item(id,i);
                    CHECK(cm_put(m,k,stamp(k)));
                    CHECK(cm_put(m,SIZE_MAX-id,stamp(i)));
                    j->writes+=2;
                } else {
                    size_t watch=(i+id)%WRITERS, tag=sentinel;
                    CHECK(probe(m,g,SIZE_MAX-watch,&tag));
                    size_t p=tag>>32;
                    CHECK(p>=last[watch] && p<=COUNT && tag==stamp(p));
                    last[watch]=p;
                    /* The watermark is stored after the corresponding item. */
                    size_t k=p ? item(watch,p) : 0;
                    expect(m,g,k,p!=0,stamp(k));
                    size_t cand=item(watch,i), first=sentinel,second=sentinel;
                    bool hit=probe(m,g,cand,&first);
                    CHECK((hit || p<i) && first==(hit ? stamp(cand) : sentinel));
                    bool again=probe(m,g,cand,&second);
                    CHECK((again || !hit) && second==(again ? stamp(cand) : sentinel));
                    expect(m,g,WRITERS*COUNT+i,false,0);
                    j->reads+=5;
                }
            }
            if (id==WRITERS+1)
                leave(g);
        }
        meet(&race);
    }
    leave(anchor);
    return NULL;
}

static size_t parallel(size_t width)
{
    CMap *m=cm_create(width);
    CHECK(m);
    for (size_t i=0;i<WRITERS;++i)
        CHECK(cm_put(m,SIZE_MAX-i,stamp(0)));
    Job jobs[WORKERS];
    pthread_t th[WORKERS];
    CHECK(!pthread_barrier_init(&race,NULL,WORKERS));
    for (size_t i=0;i<WORKERS;++i) {
        jobs[i]=(Job){.m=m,.id=i};
        CHECK(!pthread_create(&th[i],NULL,worker,&jobs[i]));
    }
    size_t freed=0;
    for (size_t i=0;i<WORKERS;++i) {
        CHECK(!pthread_join(th[i],NULL));
        CHECK(jobs[i].writes==(i<WRITERS ? COUNT*2 : 0));
        CHECK(jobs[i].reads==(i>=WRITERS && i<WRITERS+READERS ? COUNT*5 : 0));
        CHECK(jobs[i].passes==(i>=WRITERS+READERS ? 2*(ROUNDS+1) : 0));
        freed+=jobs[i].freed;
    }
    CHECK(!pthread_barrier_destroy(&race));
    size_t expected=0;
#ifdef AUDIT
    size_t retained=overhead(width);
#endif
    for (size_t b=0;b<width;++b) {
        size_t used=WRITERS*COUNT/width, cap=15;
        for (size_t i=0;i<WRITERS;++i)
            used+=((SIZE_MAX-i)%width==b);
        while (cap/2<used) {
            cap=2*cap+1;
            ++expected;
        }
#ifdef AUDIT
        retained+=table(cap);
#endif
    }
    CHECK(freed && freed==expected && !cm_collect(m));
    CHECK_BYTES(retained);
    for (size_t i=1;i<=WRITERS*COUNT;++i)
        expect(m,NULL,i,true,stamp(i));
    for (size_t i=0;i<WRITERS;++i)
        expect(m,NULL,SIZE_MAX-i,true,stamp(COUNT));
    cm_destroy(m);
    drained();
    return freed;
}

#ifdef CM_TEST_HOOKS
/* Per-thread ordered breakpoints. The controller must finish its interfering
   operations before the worker can pass the second rendezvous. */
typedef struct Stop {
    unsigned event;
    size_t key;
} Stop;
typedef struct Task {
    CMap *m;
    pthread_barrier_t gate;
    Stop script[4];
    size_t next;
    pthread_t thread;
    size_t key,word,freed;
    bool hit;
} Task;
static _Thread_local Task *arm;
static _Atomic size_t stopped[11];

void cm_hook(unsigned event,size_t key)
{
    if (!arm)
        return;
    CHECK(arm->next<4);
    Stop s=arm->script[arm->next];
    if (event==s.event && key==s.key) {
        ++arm->next;
        ++stopped[event];
        meet(&arm->gate);
        meet(&arm->gate);
    }
}

static void *scripted(void *arg)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    Task *t=arg;
    arm=t;
    unsigned first=t->script[0].event;
    if (first==10)
        t->freed=cm_collect(t->m);
    else if (first==5)
        CHECK(cm_put(t->m,t->key,t->word));
    else
        expect(t->m,NULL,t->key,t->hit,t->word);
    CHECK(!t->script[t->next].event);
    arm=NULL;
    return NULL;
}

static void start(Task *t)
{
    CHECK(!pthread_barrier_init(&t->gate,NULL,2));
    CHECK(!pthread_create(&t->thread,NULL,scripted,t));
    meet(&t->gate);
}

static void advance(Task *t) { meet(&t->gate); meet(&t->gate); }

static void finish(Task *t)
{
    meet(&t->gate);
    CHECK(!pthread_join(t->thread,NULL));
    CHECK(!pthread_barrier_destroy(&t->gate));
}

static CMap *small(size_t width)
{
    CMap *m=cm_create(width);
    CHECK(m);
    for (size_t i=1;i<=7*width;++i)
        CHECK(cm_put(m,i,i));
    return m;
}

static void pause_reader(unsigned event,bool hit)
{
    CMap *m=small(1);
    size_t key=hit ? 7 : 8;
    Task t={.m=m,.key=key,.word=event==7 ? 999 : 777,.hit=hit,.script={{event,event==7 ? 1 : key}}};
    start(&t);
    CHECK(cm_put(m,7,777));
    for (size_t i=8;i<=4096;++i) {
        CHECK(cm_put(m,i,i));
        if (!(i&(i-1)))
            CHECK(!cm_collect(m));
    }
    CHECK(cm_put(m,7,999));
    expect(m,NULL,7,true,999);
    CHECK(!cm_collect(m));
    finish(&t);
    CHECK(cm_collect(m)==10 && !cm_collect(m));
    CHECK_BYTES(overhead(1)+table(16383));
    cm_destroy(m);
    drained();
}

/* Suspend the reader between its clock load and CAS. Collect an old
   generation even though a stale stamp appears AFTER its slot was sampled.
   The reader can only capture the new root. */
static void stale_announcement(void)
{
    CMap *m=small(1);
    Task r={.m=m,.key=8,.word=88,.hit=true,.script={{6,1},{7,1},{1,8}}};
    start(&r);
    CHECK(cm_put(m,8,88));
    Task c={.m=m,.script={{10,255},{9,1}}};
    start(&c);
    advance(&r);
    advance(&r);
    advance(&c);
    CHECK_BYTES(overhead(1)+table(15)+table(31));
    finish(&c);
    CHECK(c.freed==1);
    CHECK_BYTES(overhead(1)+table(31));
    finish(&r);
    CHECK(!cm_collect(m));
    cm_destroy(m);
    drained();
}

static void slot_reuse(void)
{
    CMap *m=small(1);
    CMGuard *g[SLOTS];
    for (size_t i=0;i<SLOTS;++i) {
        g[i]=pin(m);
        CHECK(g[i]);
    }
    CHECK(cm_put(m,8,88));
    Task c={.m=m,.script={{10,0}}};
    start(&c);
    for (size_t i=0;i<SLOTS;++i)
        leave(g[i]);
    for (size_t i=0;i<SLOTS;++i) {
        g[i]=pin(m);
        CHECK(g[i]);
    }
    finish(&c);
    CHECK(!c.freed && cm_collect(m)==1);
    for (size_t i=0;i<SLOTS;++i) {
        expect(m,g[i],8,true,88);
        leave(g[i]);
    }
    cm_destroy(m);
    drained();
}

/* A collector must not reuse the result of the first scan for a retirement
   that happens on the next shard after those observations. */
static void between_shards(void)
{
    CMap *m=small(2);
    CHECK(cm_put(m,16,160));
    Task c={.m=m,.script={{10,255},{9,1},{10,255}}};
    start(&c);
    CMGuard *g=pin(m);
    CHECK(g);
    CHECK(cm_put(m,15,150));
    advance(&c);
    advance(&c);
    finish(&c);
    CHECK(c.freed==1 && !cm_collect(m));
    CHECK_BYTES(overhead(2)+2*table(31)+table(15));
    expect(m,g,16,true,160);
    expect(m,g,15,true,150);
    leave(g);
    CHECK(cm_collect(m)==1);
    cm_destroy(m);
    drained();
}

static void paused_writer(void)
{
    CMap *m=small(1);
    Task w={.m=m,.key=8,.word=88,.script={{5,8},{8,1}}};
    start(&w);
    CMGuard *before=pin(m);
    CHECK(before);
    for (size_t i=0;i<1024;++i) {
        expect(m,before,8,true,88);
        expect(m,NULL,8,true,88);
    }
    advance(&w);
    CMGuard *after=pin(m);
    CHECK(after);
    for (size_t i=0;i<1024;++i) {
        expect(m,after,8,true,88);
        expect(m,NULL,8,true,88);
    }
    finish(&w);
    CHECK(!cm_collect(m));
    leave(before);
    CHECK(cm_collect(m)==1);
    expect(m,after,8,true,88);
    leave(after);
    cm_destroy(m);
    drained();
}

static void schedules(void)
{
    pause_reader(1,true);
    pause_reader(1,false);
    pause_reader(4,true);
    pause_reader(7,true);
    stale_announcement();
    slot_reuse();
    between_shards();
    paused_writer();
    size_t expected[]={0,3,0,0,1,1,1,2,1,2,4};
    for (size_t i=0;i<=10;++i)
        CHECK(stopped[i]==expected[i]);
}
#endif

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    saturation();
    staggered();
    size_t retired=0;
    for (size_t w=0;w<WIDTHS;++w)
        retired+=parallel((size_t)1<<w);
    printf("{\"widths\":%d,\"joined\":%d,\"sweep_passes\":%d,"
           "\"guarded_reads\":%d,\"scalar_reads\":%d,\"writes\":%d,"
           "\"freed_under_overlapping_guards\":%zu,\"slots_filled\":%d",
           WIDTHS,WIDTHS*WORKERS,WIDTHS*COLLECTORS*2*(ROUNDS+1),
           WIDTHS*2*COUNT*5,WIDTHS*2*COUNT*5,WIDTHS*WRITERS*COUNT*2,retired,SLOTS);
#ifdef AUDIT
    faults();
#ifdef CM_TEST_HOOKS
    schedules();
    printf(",\"forced_schedules\":8,\"reads_while_writer_locked\":4096,"
           "\"resizes_per_paused_reader\":10");
#endif
    drained();
    CHECK(denials==21 && slow==2 && locks>0);
    printf(",\"audit\":{\"map_blocks\":%zu,\"generation_blocks\":%zu,\"released\":%zu,"
           "\"bytes_requested\":%zu,\"bytes_outstanding\":%zu,\"mutex_inits\":%zu,"
           "\"mutex_destroys\":%zu,\"locks\":%zu,\"unlocks\":%zu,\"saturated_locks\":%zu,"
           "\"allocation_denials\":%zu,\"init_denials\":9}",
           maps,generations,releases,total,bytes,inits,destroys,(size_t)locks,
           (size_t)unlocks,(size_t)slow,denials);
#endif
    puts("}");
    return 0;
}
