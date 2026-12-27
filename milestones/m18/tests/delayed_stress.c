/* Exercise M18 without relying on private structs. GNU ld interposes calls
   from the released object. An additional test build records migration work
   and uses barriers at selected instructions to force exact interleavings. */
#define _POSIX_C_SOURCE 200809L
#include "delayed_map.h"
#include "dispatch.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"delayed_stress.c:%d: %s\n",__LINE__,#x); abort(); } } while (0)
/* Test oracle uses ceilings of actual array lengths. The provider derives
   the two spans from a unit size and powers of two instead. */
#ifndef CM_PROFILE
#define CM_PROFILE 0
#endif
enum { INITIALIZE=CM_PROFILE==2 ? 32 : 64, VISIT=CM_PROFILE==1 ? 32 : 16 };
static size_t movement(size_t cap)
{
    return cap/2+1-(cap+VISIT-1)/VISIT;
}
static size_t reservation(size_t cap)
{
    return movement(cap)-(2*cap+1+INITIALIZE-1)/INITIALIZE;
}

static const size_t miss = SIZE_MAX-99;

static void expect(CMap *m,CMGuard *g,size_t k,bool hit,size_t v)
{
    size_t word=miss;
    CHECK((g ? cm_lookup(g,k,&word) : cm_get(m,k,&word)) == hit);
    CHECK(word==(hit ? v : miss));
}

extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);
extern int __real_pthread_mutex_init(pthread_mutex_t *,const pthread_mutexattr_t *);
extern int __real_pthread_mutex_destroy(pthread_mutex_t *);
extern int __real_pthread_mutex_lock(pthread_mutex_t *);
extern int __real_pthread_mutex_unlock(pthread_mutex_t *);

static struct Block {void *p; size_t n;} blocks[4096];
static atomic_flag book=ATOMIC_FLAG_INIT;
static size_t maps,gens,releases,bytes,requested,denials,inits,destroys,init_denials;
static _Atomic size_t locks,unlocks;
static _Thread_local size_t fail_alloc,fail_init;

static size_t table(size_t c) { return 24+16*c; }
static size_t overhead(size_t n) { return 16512+128*n; }

static bool refuse(void)
{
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
    while (i<4096 && blocks[i].p)
        ++i;
    CHECK(i<4096);
    blocks[i]=(struct Block){p,n};
    bytes+=n;
    requested+=n;
    maps+=map;
    gens+=!map;
    atomic_flag_clear(&book);
    return p;
}

void *__wrap_malloc(size_t n)
{
    if (refuse()) return NULL;
    /* Poison malloc storage so accidental reliance on zero pages is visible. */
    return memset(record(__real_malloc(n),n,false),0xa5,n);
}

void *__wrap_calloc(size_t n,size_t z)
{
    return refuse() ? NULL : record(__real_calloc(n,z),n*z,false);
}

void *__wrap_aligned_alloc(size_t a,size_t n)
{
    if (refuse()) return NULL;
    return memset(record(__real_aligned_alloc(a,n),n,true),0xa5,n);
}

void __wrap_free(void *p)
{
    if (p) {
        while (atomic_flag_test_and_set(&book)) {}
        size_t i=0;
        while (i<4096 && blocks[i].p!=p)
            ++i;
        CHECK(i<4096 && bytes>=blocks[i].n);
        bytes-=blocks[i].n;
        blocks[i]=(struct Block){0};
        ++releases;
        atomic_flag_clear(&book);
    }
    __real_free(p);
}

int __wrap_pthread_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a)
{
    if (fail_init && !--fail_init) {
        ++init_denials;
        return 1;
    }
    int rc=__real_pthread_mutex_init(m,a);
    inits+=!rc;
    return rc;
}
int __wrap_pthread_mutex_destroy(pthread_mutex_t *m)
{
    int rc=__real_pthread_mutex_destroy(m);
    destroys+=!rc;
    return rc;
}
int __wrap_pthread_mutex_lock(pthread_mutex_t *m)
{
    ++locks;
    return __real_pthread_mutex_lock(m);
}
int __wrap_pthread_mutex_unlock(pthread_mutex_t *m)
{
    ++unlocks;
    return __real_pthread_mutex_unlock(m);
}

static void drained(void)
{
    CHECK(inits==destroys && maps+gens==releases && bytes==0 && locks==unlocks);
    for (size_t i=0;i<4096;++i)
        CHECK(!blocks[i].p);
}

/* Each failed reservation must leave the active generation intact,
   including the failure followed by a retry in the same batch. */
static void faults(void)
{
    fail_alloc=1;
    CHECK(!cm_create(1) && !fail_alloc);
    for (size_t i=1;i<=256;i*=2) {
        fail_init=i;
        CHECK(!cm_create(256) && !fail_init);
        drained();
    }
    CMap *m=cm_create(1);
    CHECK(m && bytes==overhead(1));
    size_t cap=0,used=0;
    for (size_t j=0;j<13;++j) {
        size_t before=bytes;
        CMGuard *g=cm_pin(m);
        CHECK(g);
        fail_alloc=1;
        CHECK(!cm_put(m,0,0));
        if (used)
            CHECK(cm_put(m,used,used+99));
        CHECK(fail_alloc && !cm_put(m,used+1,1) && !fail_alloc && bytes==before);
        expect(m,g,used+1,false,0);
        for (size_t i=1;i<=used;++i)
            expect(m,g,i,true,i+99);
        CHECK(!cm_collect(m));
        CMRequest q[]={{used+1,20,true},{used+1,44,false},{used+1,used+100,true},{used+1,45,false}};
        CMResult r[4];
        fail_alloc=1;
        CMDecision d=cm_dispatch(m,q,r,4,1,2,(CMPolicy){4,50},false);
        CHECK(!fail_alloc && d.take==4 && d.trigger==CM_FULL);
        CHECK(!r[0].ok && r[0].value==20 && !r[1].ok && r[1].value==44 &&
              r[2].ok && r[2].value==used+100 && r[3].ok && r[3].value==used+100);
        ++used;
        cap=cap ? 2*cap+1 : 15;
        CHECK(bytes==before+table(cap));
        /* A reservation itself has no effect on the retirement list. */
        CHECK(!cm_collect(m));
        while (used<reservation(cap)) {
            ++used;
            CHECK(cm_put(m,used,used+99));
        }
        CHECK(bytes==before+table(cap) && !cm_collect(m));
        expect(m,g,used,true,used+99);
        cm_unpin(g);
        CHECK(cm_collect(m)==(j!=0) && !cm_collect(m));
        CHECK(bytes==overhead(1)+table(cap));
    }
    cm_destroy(m);
    drained();
}

/* Destroy with and without a sweep at every distinct-insert position
   through six cutovers. Existing-key writes must leave progress unchanged. */
static size_t partials;
static void partial(void)
{
    for (size_t count=0;count<=256;++count) {
        for (size_t sweep=0;sweep<2;++sweep) {
            CMap *m=cm_create(1);
            CHECK(m);
            CMGuard *g=cm_pin(m);
            CHECK(g);
            for (size_t k=1;k<=count;++k)
                CHECK(cm_put(m,k,k));
            size_t all=0,retired=0,cap=0;
            if (count) {
                cap=15;
                while (cap/2<count) {
                    all+=table(cap);
                    ++retired;
                    cap=cap*2+1;
                }
            }
            size_t live=overhead(1)+(cap ? table(cap) : 0);
            if (cap && count>reservation(cap)) {
                ++partials;
                live+=table(2*cap+1);
            }
            CHECK(bytes==live+all && !cm_collect(m));
            cm_unpin(g);
            if (sweep)
                CHECK(cm_collect(m)==retired && !cm_collect(m));
            for (size_t k=1;k<=count;++k) {
                expect(m,NULL,k,true,k);
                CHECK(cm_put(m,k,~k));
            }
            CHECK(bytes==live+(sweep ? 0 : all));
            cm_destroy(m);
            drained();
        }
    }
}

/* All keys target a single slot at every tested capacity. One run starts
   at slot zero, the other at the last slot to force wraparound. The slot
   used for a fresh key is known without inspecting the implementation. */
enum { LIMIT=1024 };
static const size_t period=450507089987955ULL; /* lcm(15,31,...,4095) */
static size_t key(size_t i,size_t wrap) { return i*period-wrap; }

#ifdef CM_TEST_HOOKS
typedef struct Stop { unsigned event; size_t key; } Stop;
typedef struct Task {
    CMap *map;
    pthread_barrier_t gate;
    pthread_t worker;
    Stop script[5];
    size_t next,k,v;
    bool write,hit,sweep;
} Task;
static _Thread_local Task *armed;
static size_t pauses,held_reads;
static bool watching;
static struct Work {
    size_t reserve,init,scan,mirrors,copies,publish,retire;
    size_t init_from,scan_from,k;
} work;
static size_t init_slots,scan_slots,mirrored_new,mirrored_old,copies,published;

static void meet(pthread_barrier_t *gate)
{
    int rc=pthread_barrier_wait(gate);
    CHECK(!rc || rc==PTHREAD_BARRIER_SERIAL_THREAD);
}

void cm_hook(unsigned event,size_t x)
{
    if (watching) {
        switch (event) {
        case 14: CHECK(!work.reserve); work.reserve=x; break;
        case 11: CHECK(x==work.init_from+work.init); ++work.init; break;
        case 12: CHECK(x==work.scan_from+work.scan); ++work.scan; break;
        case 13: CHECK(x==work.k); ++work.mirrors; break;
        case 15: CHECK(x); ++work.copies; break;
        case 5: CHECK(x==work.k); ++work.publish; break;
        case 8: CHECK(x); ++work.retire; break;
        }
    }
    if (armed) {
        CHECK(armed->next<5);
        Stop s=armed->script[armed->next];
        if (s.event==event && s.key==x) {
            ++armed->next;
            meet(&armed->gate);
            meet(&armed->gate);
        }
    }
}

static size_t shorter(size_t a,size_t b) { return a<b ? a : b; }

static void checked_put(CMap *m,size_t k,size_t v,size_t cap,size_t used,
                        bool fresh,size_t index,size_t wrap)
{
    size_t a=cap ? reservation(cap) : 0, b=cap ? movement(cap) : 0;
    bool first=!cap, final=cap && fresh && used==cap/2;
    bool zero=cap && fresh && used>=a && used<b;
    bool move=cap && used>=b;
    size_t init=zero ? (used-a)*INITIALIZE : 0, scan=move ? (used-b)*VISIT : 0;
    size_t size=cap ? cap*2+1 : 15;
    work=(struct Work){.init_from=init,.scan_from=scan,.k=k};
    watching=true;
    CHECK(cm_put(m,k,v));
    watching=false;
    CHECK(work.reserve==((first || (fresh && used==a)) ? size : 0));
    CHECK(work.init==(first ? 15 : (zero ? shorter(size-init,INITIALIZE) : 0)));
    CHECK(work.scan==((move && fresh) ? shorter(cap-scan,VISIT) : 0));
    CHECK(work.mirrors==(move && !final && index<scan));
    CHECK(work.publish==(first || final) && work.retire==final);
    CHECK(work.init<=INITIALIZE && work.scan<=VISIT && !(work.init && work.scan));
    size_t expected=0;
    for (size_t x=scan;x<scan+work.scan;++x) {
        /* During a nonfinal step the new item is already visible. */
        size_t occupied=used+!final;
        if (x<occupied-wrap || (wrap && x==cap-1)) ++expected;
    }
    CHECK(work.copies==expected);
    init_slots+=work.init;
    scan_slots+=work.scan;
    copies+=work.copies;
    published+=work.publish;
    if (fresh) mirrored_new+=work.mirrors;
    else mirrored_old+=work.mirrors;
}
#else
#define checked_put(m,k,v,cap,used,fresh,index,wrap) CHECK(cm_put(m,k,v))
#endif

static void collisions(size_t wrap)
{
    CMap *m=cm_create(1);
    CHECK(m);
    size_t values[LIMIT+1]={0};
    size_t cap=0;
    CMGuard *g=cm_pin(m);
    CHECK(g);
    for (size_t i=1;i<=LIMIT;++i) {
        size_t k=key(i,wrap);
        bool first=!cap, last=cap && i>cap/2;
        CHECK(!cap || k%cap==(wrap ? cap-1 : 0));
        expect(m,g,k,false,0);
        values[i]=~k;
        checked_put(m,k,values[i],cap,i-1,true,i-1-wrap,wrap);
        expect(m,g,k,true,values[i]);
        if (last || first) {
            cap=first ? 15 : cap*2+1;
            for (size_t j=1;j<=i;++j)
                expect(m,g,key(j,wrap),true,values[j]);
        } else {
            /* The most recently added key has a known slot. Overwriting
               it can cross the copy cursor without consuming another step. */
            values[i]=i%2 ? 0 : SIZE_MAX;
            checked_put(m,k,values[i],cap,i,false,i-1-wrap,wrap);
            expect(m,g,k,true,values[i]);
        }
        size_t other=1+(i*17%137)%i;
        values[other]=k+1;
        CHECK(cm_put(m,key(other,wrap),values[other]));
        CHECK(!cm_put(m,0,0));
        if (!(i%8)) CHECK(!cm_collect(m));
    }
    expect(m,g,key(LIMIT+1,wrap),false,0);
    cm_unpin(g);
    CHECK(cm_collect(m)==8 && !cm_collect(m));
    for (size_t i=1;i<=LIMIT;++i)
        expect(m,NULL,key(i,wrap),true,values[i]);
    cm_destroy(m);
    drained();
}

/* Batch boundary near the final slice. Distinct keys have disjoint
   logical identities per shard, irrespective of batch grouping order. */
static void mixed_batch(void)
{
    CMap *m=cm_create(4);
    CHECK(m);
    CMGuard *g=cm_pin(m);
    CHECK(g);
    for (size_t round=0;round<20;++round) {
        CMRequest q[64];
        CMResult r[64];
        for (size_t j=0;j<16;++j) {
            size_t i=1+round*16+j;
            size_t k=key(i,0); /* odd stride, four shards */
            q[j]=(CMRequest){k,i,true};
            q[j+16]=(CMRequest){k,miss,false};
            q[j+32]=(CMRequest){k,~i,true};
            q[j+48]=(CMRequest){k,miss,false};
        }
        CHECK(cm_batch(m,q,r,64));
        for (size_t j=0;j<16;++j) {
            size_t i=1+round*16+j;
            CHECK(r[j].ok && r[j].value==i && r[j+16].ok && r[j+16].value==i);
            CHECK(r[j+32].ok && r[j+32].value==~i && r[j+48].ok && r[j+48].value==~i);
            expect(m,g,key(i,0),true,~i);
        }
        CHECK(!cm_collect(m));
    }
    cm_unpin(g);
    CHECK(cm_collect(m)==4*4 && !cm_collect(m));
    for (size_t i=1;i<=320;++i)
        expect(m,NULL,key(i,0),true,~i);
    cm_destroy(m);
    drained();
}

#ifdef CM_TEST_HOOKS
/* The viewer replays all successful writes across one resize, on the same
   input for each profile. The final row follows unpin and collection.
   The next slot after a scan can be a hole. A subsequent new key and an
   immediate overwrite of it must both be mirrored to the private table. */
static void capture(void)
{
    CMap *m=cm_create(1);
    CHECK(m);
    for (size_t i=1;i<=768;++i) CHECK(cm_put(m,i,i));
    CHECK(cm_collect(m)==7);
    CMGuard *g=cm_pin(m);
    CHECK(g && bytes==overhead(1)+table(2047));
    size_t clear=0,scan=0,count=768;
    printf(",\"timeline\":[");
    for (size_t j=0;j<=258;++j) {
        bool overwrite=j==233, swept=j==258;
        size_t k=0;
        work=(struct Work){.init_from=clear,.scan_from=scan};
        if (swept) {
            cm_unpin(g);
            g=NULL;
            CHECK(cm_collect(m)==1);
        } else if (j) {
            k=overwrite ? 1000 : ++count;
            work.k=k;
            watching=true;
            CHECK(cm_put(m,k,overwrite ? 7000 : k));
            watching=false;
            clear+=work.init;
            scan+=work.scan;
        }
        CHECK(!cm_collect(m));
        CHECK(!work.init || (!work.scan && clear<=4095));
        CHECK(!work.scan || (clear==4095 && scan<=2047));
        CHECK(k!=1000 || work.mirrors==1);
        CHECK(work.publish==(k==1024) && work.publish==work.retire);
        size_t visible=count<1000 ? 0 : j>=233 ? 7000 : 1000;
        expect(m,g,1000,count>=1000,visible);
        expect(m,g,1024,count>=1024,1024);
        CHECK(bytes==overhead(1)+(swept ? 0 : table(2047))+(clear ? table(4095) : 0));
        printf("%s[%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu]",
               j ? "," : "",count,k,work.reserve,work.init,work.scan,work.copies,work.mirrors,
               clear,scan,work.publish,visible,bytes-overhead(1));
    }
    printf("]");
    for (size_t k=1;k<=1024;++k) expect(m,NULL,k,true,k==1000 ? 7000 : k);
    cm_destroy(m);
    drained();
}

static void *scripted(void *arg)
{
    Task *t=arg;
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    armed=t;
    if (t->sweep) CHECK(cm_collect(t->map)==9);
    else if (t->write) CHECK(cm_put(t->map,t->k,t->v));
    else expect(t->map,NULL,t->k,t->hit,t->v);
    CHECK(!t->script[t->next].event);
    armed=NULL;
    return NULL;
}

static void start(Task *t)
{
    CHECK(!pthread_barrier_init(&t->gate,NULL,2));
    CHECK(!pthread_create(&t->worker,NULL,scripted,t));
    meet(&t->gate);
    ++pauses;
}
static void advance(Task *t) { meet(&t->gate); meet(&t->gate); ++pauses; }
static void finish(Task *t)
{
    meet(&t->gate);
    CHECK(!pthread_join(t->worker,NULL));
    CHECK(!pthread_barrier_destroy(&t->gate));
}

/* Observe the public root while the writer holds its mutex, including on
   each side of the release point. No reader can depend on that mutex. */
static void reads(CMap *m,size_t k,bool hit,size_t v)
{
    CMGuard *g=cm_pin(m);
    CHECK(g);
    size_t prior=locks;
    for (size_t i=0;i<512;++i) {
        expect(m,g,k,hit,v);
        expect(m,NULL,k,hit,v);
        held_reads+=2;
    }
    CHECK(locks==prior);
    cm_unpin(g);
}

static void forced(void)
{
    CMap *m=cm_create(1);
    CHECK(m);
    const size_t a=reservation(255), b=movement(255);
    for (size_t i=1;i<=a;++i) CHECK(cm_put(m,i,i));
    CHECK(cm_collect(m)==4);
    Task init={.map=m,.write=true,.k=a+1,.v=a+1,.script={{14,511},{11,0}}};
    start(&init);
    reads(m,a+1,false,0);
    advance(&init);
    reads(m,a+1,true,a+1);
    finish(&init);
    for (size_t i=a+2;i<=b;++i) CHECK(cm_put(m,i,i));
    Task scan={.map=m,.write=true,.k=b+1,.v=b+1,.script={{12,0},{15,7}}};
    start(&scan);
    reads(m,b+1,true,b+1);
    advance(&scan);
    reads(m,1,true,1);
    finish(&scan);
    for (size_t i=b+2;i<=126;++i) CHECK(cm_put(m,i,i));
    Task insert={.map=m,.write=true,.k=127,.v=127,.script={{13,127}}};
    start(&insert);
    reads(m,127,true,127);
    finish(&insert);
    Task hit={.map=m,.hit=true,.k=127,.v=1500,.script={{4,127}}};
    Task absent={.map=m,.k=128,.script={{1,128}}};
    start(&hit);
    start(&absent);
    Task update={.map=m,.write=true,.k=127,.v=1500,.script={{13,127}}};
    start(&update);
    reads(m,127,true,1500);
    finish(&update);
    Task swap={.map=m,.write=true,.k=128,.v=128,
               .script={{12,256-VISIT},{3,128},{5,128},{8,5}}};
    start(&swap);
    reads(m,128,false,0);
    advance(&swap);
    reads(m,128,false,0);
    advance(&swap);
    reads(m,128,true,128);
    advance(&swap);
    reads(m,127,true,1500);
    finish(&swap);
    CHECK(!cm_collect(m));
    CHECK(cm_put(m,127,1501));
    expect(m,NULL,127,true,1501);
    expect(m,NULL,128,true,128);
    finish(&absent);
    CHECK(!cm_collect(m));
    for (size_t i=129;i<=32768;++i) CHECK(cm_put(m,i,i));
    CHECK(!cm_collect(m));
    finish(&hit);
    /* At a sweep, stop just before the newest and oldest eligible free.
       A still-pinned current reader cannot depend on the shard mutex. */
    CMGuard *recent=cm_pin(m);
    CHECK(recent);
    Task free_old={.map=m,.sweep=true,.script={{9,13},{9,5}}};
    start(&free_old);
    reads(m,127,true,1501);
    advance(&free_old);
    reads(m,32768,true,32768);
    finish(&free_old);
    CHECK(!cm_collect(m) && bytes==overhead(1)+table(131071));
    expect(m,recent,127,true,1501);
    cm_unpin(recent);
    cm_destroy(m);
    drained();
}
#endif

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    faults();
    partial();
    collisions(0);
    collisions(1);
    mixed_batch();
    CHECK(denials==27 && init_denials==9);
    printf("{\"allocation_denials\":%zu,\"init_denials\":%zu,\"teardowns\":514,"
           "\"partial_teardowns\":%zu,\"collision_keys\":%d,\"batch_items\":1280",
           denials,init_denials,partials,2*LIMIT);
#ifdef CM_TEST_HOOKS
    capture();
    forced();
    CHECK(mirrored_new && mirrored_old && copies && init_slots && scan_slots && published==18);
    printf(",\"pauses\":%zu,\"reads_while_locked\":%zu,\"delayed_resizes\":9,"
           "\"measured_work\":{\"initializations\":%zu,\"slot_scans\":%zu,\"copies\":%zu,"
           "\"mirrored_inserts\":%zu,\"mirrored_overwrites\":%zu,\"publications\":%zu}",
           pauses,held_reads,init_slots,scan_slots,copies,mirrored_new,mirrored_old,published);
#endif
    drained();
    printf(",\"audit\":{\"map_blocks\":%zu,\"generation_blocks\":%zu,\"released\":%zu,"
           "\"bytes_requested\":%zu,\"bytes_outstanding\":%zu,\"mutex_inits\":%zu,"
           "\"mutex_destroys\":%zu,\"locks\":%zu,\"unlocks\":%zu}}\n",
           maps,gens,releases,requested,bytes,inits,destroys,(size_t)locks,(size_t)unlocks);
    return 0;
}
