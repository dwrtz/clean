/* Exercise M17 without relying on private structs. GNU ld interposes calls
   from the released object. An additional test build records migration work
   and uses barriers at selected instructions to force exact interleavings. */
#define _POSIX_C_SOURCE 200809L
#include "segmented_map.h"
#include "dispatch.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"segmented_stress.c:%d: %s\n",__LINE__,#x); abort(); } } while (0)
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

static struct Block {void *p; size_t n; bool map;} blocks[4096];
static atomic_flag book=ATOMIC_FLAG_INIT;
#ifdef CM_TEST_HOOKS
/* Track one four-segment generation through publication and reclamation. */
static bool recording,disposing;
static void *parts[5];
static size_t received,ordered;
#endif
static size_t maps,gens,releases,bytes,requested,denials,inits,destroys,init_denials;
static _Atomic size_t locks,unlocks;
static _Thread_local size_t fail_alloc,fail_init;

static size_t directory(size_t c) { return 32+8*((c+1023)/1024); }
static size_t table(size_t c) { return directory(c)+16*c; }
static size_t shorter(size_t a,size_t b) { return a<b ? a : b; }

/* Live bytes in the private successor, including uninitialized slots
   in its last attached block. Never charge for an absent segment. */
static size_t building(size_t c,size_t count)
{
    size_t q=(c+1)/8, start=4*q-2*((q+3)/4);
    if (!c || count<=start) return 0;
    size_t cells=shorter(2*c+1,1024*((count-start+15)/16));
    return directory(2*c+1)+16*cells;
}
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
    blocks[i]=(struct Block){p,n,map};
    bytes+=n;
    requested+=n;
#ifdef CM_TEST_HOOKS
    if (recording) {
        const size_t sizes[]={64,16384,16384,16384,16368};
        CHECK(!map && received<5 && sizes[received]==n);
        parts[received++]=p;
    }
#endif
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
#ifdef CM_TEST_HOOKS
        if (disposing) {
            CHECK(ordered<5 && parts[(ordered+1)%5]==p);
            ++ordered;
        }
#endif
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

/* In single-threaded fault tests, compare old allocations byte for byte,
   including the poisoned bytes of a partially initialized successor. */
static void reject(CMap *m,CMGuard *g,size_t k,size_t nth)
{
    static unsigned char image[1024*1024];
    struct Block layout[4096];
    memcpy(layout,blocks,sizeof layout);
    size_t n=0, before=bytes, frees=releases;
    for (size_t i=0;i<4096;++i) {
        if (!blocks[i].p || blocks[i].map) continue;
        CHECK(n+blocks[i].n<=sizeof image);
        memcpy(image+n,blocks[i].p,blocks[i].n);
        n+=blocks[i].n;
    }
    fail_alloc=nth;
    CHECK(!cm_put(m,k,1) && !fail_alloc);
    CHECK(bytes==before && releases==frees+nth-1);
    for (size_t i=4096;i--;) {
        CHECK(layout[i].p==blocks[i].p && layout[i].n==blocks[i].n);
        if (!blocks[i].p || blocks[i].map) continue;
        n-=blocks[i].n;
        CHECK(!memcmp(image+n,blocks[i].p,blocks[i].n));
    }
    expect(m,g,k,false,0);
    for (size_t i=1;i<k;++i) expect(m,g,i,true,i+99);
    CHECK(!cm_collect(m));
}

/* Reject every allocation through a 32-segment generation. Repeat a
   denial and a retry inside a single dispatched group. */
static size_t directories,segments;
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
    size_t cap=0;
    for (size_t k=1;k<=8192;++k) {
        size_t u=k-1,q=(cap+1)/8,r=(q+3)/4,start=4*q-2*r;
        bool first=u==start;
        bool attach=first || (u>start && u<4*q-r && !((u-start)%16));
        bool publish=cap && u==cap/2;
        CMGuard *g=cm_pin(m);
        CHECK(g);
        if (attach) {
            if (first) {
                ++directories;
                reject(m,g,k,1);
            }
            ++segments;
            reject(m,g,k,first ? 2 : 1);
            /* Invalid keys and overwrites never retry the reservation. */
            fail_alloc=1;
            CHECK(!cm_put(m,0,0));
            if (u) {
                CHECK(cm_put(m,u,0));
                expect(m,g,u,true,0);
                CHECK(cm_put(m,u,u+99));
            }
            CHECK(fail_alloc);
            CMRequest req[]={{k,20,true},{k,44,false},{k,k+99,true},{k,45,false}};
            CMResult out[4];
            fail_alloc=first ? 2 : 1;
            CMDecision d=cm_dispatch(m,req,out,4,1,2,(CMPolicy){4,50},false);
            CHECK(!fail_alloc && d.take==4 && d.trigger==CM_FULL);
            CHECK(!out[0].ok && out[0].value==20 && !out[1].ok && out[1].value==44 &&
                  out[2].ok && out[2].value==k+99 && out[3].ok && out[3].value==k+99);
        } else {
            fail_alloc=1;
            CHECK(cm_put(m,k,k+99) && fail_alloc);
            fail_alloc=0;
        }
        expect(m,g,k,true,k+99);
        CHECK(!cm_collect(m));
        cm_unpin(g);
        CHECK(cm_collect(m)==publish && !cm_collect(m));
        if (!cap) cap=15;
        else if (publish) cap=2*cap+1;
        CHECK(bytes==overhead(1)+table(cap)+building(cap,k));
    }
    for (size_t k=1;k<=8192;++k) expect(m,NULL,k,true,k+99);
    cm_destroy(m);
    drained();
}

/* Destroy with and without a sweep at every distinct-insert position
   through six cutovers. Existing-key writes must leave progress unchanged. */
static size_t partials,teardowns;
static void partial(void)
{
    for (size_t count=0;count<=1024;++count) {
        /* Also destroy immediately before and after segment boundaries,
           on the copy boundary and at the four-segment cutover. */
        if (count>256 && !(count>=896 && count<=961 && count%16<=1)
                      && count!=1023 && count!=1024) continue;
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
            if (building(cap,count)) {
                ++partials;
                live+=building(cap,count);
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
            if (count>=896 && count<960 && !(count%16)) {
                fail_alloc=count==896 ? 2 : 1;
                CHECK(!cm_put(m,count+1,count+1) && !fail_alloc);
                CHECK(bytes==live+(sweep ? 0 : all));
            }
            ++teardowns;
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
    bool write,hit,collect;
} Task;
static _Thread_local Task *armed;
static size_t pauses,held_reads;
static bool watching;
static struct Work {
    size_t reserve,attach,init,scan,mirrors,copies,publish,retire;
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
        case 16: CHECK(!work.attach && x==work.init_from/1024); ++work.attach; break;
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

static void checked_put(CMap *m,size_t k,size_t v,size_t cap,size_t used,
                        bool fresh,size_t index,size_t wrap)
{
    size_t q=(cap+1)/8,r=(q+3)/4,start=4*q-2*r,copy_at=4*q-r;
    bool first=!cap, final=cap && fresh && used==cap/2;
    bool zero=cap && fresh && used>=start && used<copy_at;
    bool move=cap && used>=copy_at;
    size_t init=zero ? (used-start)*64 : 0, scan=move ? (used-copy_at)*32 : 0;
    size_t size=cap ? cap*2+1 : 15;
    work=(struct Work){.init_from=init,.scan_from=scan,.k=k};
    watching=true;
    CHECK(cm_put(m,k,v));
    watching=false;
    CHECK(work.reserve==((first || (fresh && used==start)) ? size : 0));
    CHECK(work.attach==(first || (zero && !(init%1024))));
    CHECK(work.init==(first ? 15 : (zero ? shorter(size-init,64) : 0)));
    CHECK(work.scan==((move && fresh) ? shorter(cap-scan,32) : 0));
    CHECK(work.mirrors==(move && !final && index<scan));
    CHECK(work.publish==(first || final) && work.retire==final);
    CHECK(work.init<=64 && work.scan<=32 && !(work.init && work.scan));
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

/* These clusters cross a segment boundary, or the end of a short final
   segment. Probe each on the active table and again after publication. */
static void crossing(size_t home)
{
    const size_t stride=2047*4095;
    CMap *m=cm_create(1);
    CHECK(m);
    for (size_t i=1;i<=960;++i) CHECK(cm_put(m,i,i));
    for (size_t i=1;i<=64;++i) {
        size_t k=home+i*stride;
        expect(m,NULL,k,false,0);
        CHECK(cm_put(m,k,~k));
        for (size_t j=1;j<=i;++j) {
            size_t prior=home+j*stride;
            expect(m,NULL,prior,true,j==i ? ~prior : prior+i-1);
            CHECK(cm_put(m,prior,prior+i));
        }
    }
    CHECK(cm_collect(m)==8);
    for (size_t i=1;i<=960;++i) expect(m,NULL,i,true,i);
    for (size_t i=1;i<=64;++i) {
        size_t k=home+i*stride;
        expect(m,NULL,k,true,k+64);
    }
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
/* These checkpoints are consumed by Segments.html. Every cursor and
   publication comes from the instrumented writer. Sample private storage
   through the allocator, and content only through the public guard API. */
static void capture(void)
{
    CMap *m=cm_create(1);
    CHECK(m);
    for (size_t i=1;i<=896;++i) CHECK(cm_put(m,i,i));
    CHECK(cm_collect(m)==7);
    CMGuard *g=cm_pin(m);
    CHECK(g);
    size_t keys=896, parts=0, init=0, scan=0, roots=0;
    const size_t stages[]={896,897,912,928,928,929,960,992,1023,1024,1024};
    printf(",\"timeline\":[");
    for (size_t j=0;j<sizeof stages/sizeof *stages;++j) {
        bool denied=j==4;
        size_t freed=0;
        if (denied) fail_alloc=1;
        if (j==10) {
            cm_unpin(g);
            g=NULL;
            freed=cm_collect(m);
            CHECK(freed==1);
        }
        while (keys<stages[j] || denied) {
            size_t k=keys+1;
            work=(struct Work){.init_from=init,.scan_from=scan,.k=k};
            watching=true;
            CHECK(cm_put(m,k,k)!=denied);
            watching=false;
            CHECK(!fail_alloc);
            CHECK(work.reserve==(k==897 ? 4095 : 0));
            CHECK(work.attach==(!denied && k<=960 && (k-897)%16==0));
            CHECK(work.init==(denied || k>960 ? 0 : k==960 ? 63 : 64));
            CHECK(work.scan==(k<=960 ? 0 : k==1024 ? 31 : 32));
            CHECK(work.publish==(k==1024) && work.retire==work.publish);
            if (denied) break;
            ++keys;
            parts+=work.attach;
            init+=work.init;
            scan+=work.scan;
            roots+=work.publish;
        }
        size_t v=0;
        CHECK((g ? cm_lookup(g,929,&v) : cm_get(m,929,&v))==(keys>=929));
        CHECK(v==(keys>=929 ? 929 : 0));
        CHECK(!cm_collect(m));
        size_t storage=bytes-overhead(1);
        CHECK(storage==(freed ? 0 : table(2047))+(roots ? table(4095) : building(2047,keys)));
        printf("%s[%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu]",j ? "," : "",
               keys,parts,init,scan,(size_t)denied,v,storage,roots,freed);
    }
    printf("]");
    cm_destroy(m);
    drained();
}

static void *scripted(void *arg)
{
    Task *t=arg;
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    armed=t;
    if (t->collect) CHECK(cm_collect(t->map)==t->v);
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

/* Force a reader on the old root to survive nine publications. Reuse
   its slot with a new guard after the collector has sampled it. */
static void forced(void)
{
    CMap *m=cm_create(1);
    CHECK(m);
    for (size_t i=1;i<=56;++i) CHECK(cm_put(m,i,i));
    CHECK(cm_collect(m)==3);
    Task init={.map=m,.write=true,.k=57,.v=57,.script={{14,255},{16,0},{11,0}}};
    start(&init);
    reads(m,57,false,0);
    advance(&init);
    reads(m,57,false,0);
    advance(&init);
    reads(m,57,false,0);
    finish(&init);
    for (size_t i=58;i<=60;++i) CHECK(cm_put(m,i,i));
    Task scan={.map=m,.write=true,.k=61,.v=61,.script={{12,0},{15,7}}};
    start(&scan);
    reads(m,61,true,61);
    advance(&scan);
    reads(m,1,true,1);
    finish(&scan);
    CHECK(cm_put(m,62,62));
    Task insert={.map=m,.write=true,.k=63,.v=63,.script={{13,63}}};
    start(&insert);
    reads(m,63,true,63);
    finish(&insert);
    Task hit={.map=m,.hit=true,.k=63,.v=1500,.script={{4,63}}};
    Task absent={.map=m,.k=64,.script={{1,64}}};
    start(&hit);
    start(&absent);
    Task update={.map=m,.write=true,.k=63,.v=1500,.script={{13,63}}};
    start(&update);
    reads(m,63,true,1500);
    finish(&update);
    Task swap={.map=m,.write=true,.k=64,.v=64,.script={{12,96},{3,64},{5,64},{8,4}}};
    start(&swap);
    reads(m,64,false,0);
    advance(&swap);
    reads(m,64,false,0);
    advance(&swap);
    reads(m,64,true,64);
    advance(&swap);
    reads(m,63,true,1500);
    finish(&swap);
    CHECK(!cm_collect(m));
    CHECK(cm_put(m,63,1501));
    expect(m,NULL,63,true,1501);
    expect(m,NULL,64,true,64);
    finish(&absent);
    CHECK(!cm_collect(m));
    for (size_t i=65;i<=16384;++i) CHECK(cm_put(m,i,i));
    CHECK(!cm_collect(m));
    finish(&hit);
    Task sweep={.map=m,.collect=true,.v=9,.script={{10,0},{9,12},{9,4}}};
    start(&sweep);
    CMGuard *newer=cm_pin(m);
    CHECK(newer);
    reads(m,63,true,1501);
    advance(&sweep);
    reads(m,16384,true,16384);
    advance(&sweep);
    reads(m,16383,true,16383);
    finish(&sweep);
    CHECK(!cm_collect(m) && bytes==overhead(1)+table(65535));
    expect(m,newer,63,true,1501);
    cm_unpin(newer);
    cm_destroy(m);
    drained();
}

/* Pause before dereferencing the last cell of a short far segment. The
   root may change before the reader reaches the old directory. */
static void far_reader(void)
{
    CMap *m=cm_create(1);
    CHECK(m && cm_put(m,4094,4094));
    for (size_t i=1;i<=895;++i) CHECK(cm_put(m,i,i));
    CHECK(cm_collect(m)==7);
    recording=true;
    for (size_t i=897;i<=1024;++i) CHECK(cm_put(m,i,i));
    recording=false;
    CHECK(received==5 && cm_collect(m)==1);
    for (size_t i=1025;i<=1856;++i) CHECK(cm_put(m,i,i));
    Task reader={.map=m,.k=4094,.hit=true,.v=4094,.script={{1,4094}}};
    start(&reader);
    fail_alloc=1;
    CHECK(!cm_put(m,1857,1857) && !fail_alloc);
    Task retry={.map=m,.k=1857,.write=true,.v=1857,.script={{16,4},{11,4096}}};
    start(&retry);
    reads(m,1857,false,0);
    advance(&retry);
    reads(m,4094,true,4094);
    finish(&retry);
    for (size_t i=1858;i<=2048;++i) CHECK(cm_put(m,i,i));
    expect(m,NULL,4094,true,4094);
    CHECK(cm_put(m,4094,0) && !cm_collect(m));
    expect(m,NULL,4094,true,0);
    finish(&reader);
    disposing=true;
    CHECK(cm_collect(m)==1 && ordered==5);
    disposing=false;
    CHECK(bytes==overhead(1)+table(8191));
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
    crossing(1023);
    crossing(2046);
    mixed_batch();
    CHECK(directories==12 && segments==69 && denials==159 && init_denials==9);
    printf("{\"allocation_denials\":%zu,\"init_denials\":%zu,\"teardowns\":%zu,"
           "\"directory_faults\":%zu,\"segment_faults\":%zu,\"crossing_keys\":128,"
           "\"partial_teardowns\":%zu,\"collision_keys\":%d,\"batch_items\":1280",
           denials,init_denials,teardowns,directories,segments,partials,2*LIMIT);
#ifdef CM_TEST_HOOKS
    capture();
    forced();
    far_reader();
    CHECK(denials==161);
    printf(",\"extra_hook_denials\":2,\"ordered_releases\":%zu",ordered);
    CHECK(mirrored_new && mirrored_old && copies && init_slots && scan_slots && published==18);
    printf(",\"pauses\":%zu,\"reads_while_locked\":%zu,\"delayed_resizes\":9,"
           "\"measured_work\":{\"initializations\":%zu,\"slot_scans\":%zu,\"copies\":%zu,"
           "\"mirrored_inserts\":%zu,\"mirrored_overwrites\":%zu,\"publications\":%zu}",
           pauses,held_reads,init_slots,scan_slots,copies,mirrored_new,mirrored_old,published);
#endif
    drained();
    printf(",\"audit\":{\"map_blocks\":%zu,\"table_blocks\":%zu,\"released\":%zu,"
           "\"bytes_requested\":%zu,\"bytes_outstanding\":%zu,\"mutex_inits\":%zu,"
           "\"mutex_destroys\":%zu,\"locks\":%zu,\"unlocks\":%zu}}\n",
           maps,gens,releases,requested,bytes,inits,destroys,(size_t)locks,(size_t)unlocks);
    return 0;
}
