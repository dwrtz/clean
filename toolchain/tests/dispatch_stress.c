/* Concurrent FIFO owners exercise real map calls with reproducible logical
   arrival times. No scheduler timing or particular lock order is required. */
#define _POSIX_C_SOURCE 200809L
#include "dispatch.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(p) do { if (!(p)) { fprintf(stderr,"dispatch_stress.c:%d: %s\n",__LINE__,#p); abort(); } } while (0)

enum { OWNERS = 4, ROUNDS = 64, BLOCKS = 89, STRIDE = 12, N = BLOCKS * STRIDE };
static pthread_barrier_t gate;
static const CMResult guard = {SIZE_MAX-123, false};

static void meet(void)
{
    int status = pthread_barrier_wait(&gate);
    CHECK(status == 0 || status == PTHREAD_BARRIER_SERIAL_THREAD);
}

#ifdef AUDIT
/* A second build instruments the *actual* production objects. The first
   dispatch in every worker is in flight before any worker enters cm_batch. */
extern bool __real_cm_batch(CMap *, const CMRequest *, CMResult *, size_t);
extern size_t *__real_cl_alloc(size_t);
static _Thread_local CMap *target;
static _Thread_local const CMRequest *input;
static _Thread_local CMResult *output;
static _Thread_local size_t count, fail_at;
static _Thread_local bool rendezvous;

bool __wrap_cm_batch(CMap *m, const CMRequest *q, CMResult *r, size_t n)
{
    CHECK(n && count == n && m == target && q == input && r == output);
    count = 0;
    if (rendezvous) {
        rendezvous = false;
        meet();
    }
    return __real_cm_batch(m,q,r,n);
}

size_t *__wrap_cl_alloc(size_t n)
{
    if (fail_at && --fail_at == 0)
        return NULL;
    return __real_cl_alloc(n);
}
#endif

/* Wider arithmetic provides an independent oracle for saturated deadlines. */
static CMDecision expect(CMPolicy p, size_t n, uint64_t start, uint64_t now, bool close)
{
    if (!p.cap || p.cap > 64 || (n && start > now))
        return (CMDecision){0,0,CM_INVALID};
    if (!n)
        return (CMDecision){0,0,CM_IDLE};
    __uint128_t deadline = (__uint128_t)start + p.age_ns;
    if (deadline > UINT64_MAX)
        deadline = UINT64_MAX;
    if (n < p.cap && !close && now < deadline)
        return (CMDecision){0,(uint64_t)deadline-now,CM_WAIT};
    return (CMDecision){n < p.cap ? n : p.cap,0,
        n >= p.cap ? CM_FULL : close ? CM_DRAIN : CM_AGE};
}

static void same(CMDecision a, CMDecision b)
{
    CHECK(a.take == b.take && a.delay_ns == b.delay_ns && a.trigger == b.trigger);
}

static CMDecision poll_once(CMap *m, const CMRequest *q, CMResult *r, size_t n,
                            uint64_t start, uint64_t now, CMPolicy p, bool close)
{
    CMDecision want = expect(p,n,start,now,close);
    same(cm_decide(p,n,start,now,close),want);
    if (n && (!m || !q || !r))
        want = (CMDecision){0,0,CM_INVALID};
#ifdef AUDIT
    target = m;
    input = q;
    output = r;
    count = want.take;
#endif
    CMDecision got = cm_dispatch(m,q,r,n,start,now,p,close);
    same(got,want);
#ifdef AUDIT
    CHECK(count == 0);
#endif
    return got;
}

static void answer(CMResult r, bool ok, size_t value)
{
    CHECK(r.ok == ok && r.value == value);
}

static void untouched(CMResult r)
{
    answer(r,guard.ok,guard.value);
}

static void boundaries(void)
{
    CMap *m = cm_create(4);
    CHECK(m);
    CMRequest q[] = {{1,11,true},{2,12,true},{3,13,true}};
    CMResult r[] = {guard,guard,guard,guard};
    CMPolicy p = {3,100};
    poll_once(NULL,NULL,NULL,0,UINT64_MAX,0,p,false);
    poll_once(NULL,NULL,NULL,0,0,0,(CMPolicy){0,0},true);
    for (size_t n=1; n<=3; ++n) {
        poll_once(NULL,q,r,n,5,6,p,false);
        poll_once(m,NULL,r,n,5,6,p,false);
        poll_once(m,q,NULL,n,5,6,p,false);
        poll_once(m,q,r,n,5,4,p,true);
        poll_once(m,q,r,n,5,6,(CMPolicy){0,0},true);
        poll_once(m,q,r,n,5,6,(CMPolicy){65,0},true);
    }
    poll_once(m,q,r,2,5,104,p,false);
    poll_once(m,q,r,2,UINT64_MAX-12,UINT64_MAX-1,p,false);
    for (size_t i=0; i<3; ++i) {
        size_t word = 42;
        CHECK(!cm_get(m,q[i].key,&word) && word == 42);
        untouched(r[i]);
    }
    poll_once(m,q,r,2,UINT64_MAX-12,UINT64_MAX,p,false);
    answer(r[0],true,11);
    answer(r[1],true,12);
    untouched(r[2]);
    poll_once(m,q+2,r+2,1,UINT64_MAX,UINT64_MAX,(CMPolicy){3,UINT64_MAX},false);
    answer(r[2],true,13);
    for (size_t i=0; i<3; ++i)
        q[i] = (CMRequest){i+1,0,false};
    /* Only the first cap entries are required to be contiguous. */
    poll_once(m,q,r,SIZE_MAX,0,UINT64_MAX,p,true);
    for (size_t i=0; i<3; ++i)
        answer(r[i],true,i+11);
    poll_once(m,q,r,2,10,110,p,false);
    poll_once(m,q,r,2,10,111,p,false);
    poll_once(m,q,r,1,10,10,(CMPolicy){64,0},false);
    poll_once(m,q,r,1,10,10,(CMPolicy){64,UINT64_MAX},true);
    untouched(r[3]);
    cm_destroy(m);
}

/* A late poll releases a full prefix. The surviving request retains its
   original timestamp when another request arrives, then close ends the wait. */
static void early_stop(void)
{
    CMap *m = cm_create(2);
    CHECK(m);
    CMRequest q[] = {{7,1,true},{7,2,true},{7,10,false},{8,3,true},
                     {8,11,false},{8,4,true},{8,5,true}};
    CMResult r[8];
    for (size_t i=0; i<8; ++i)
        r[i] = guard;
    CMPolicy p = {4,100};
    poll_once(m,q,r,2,0,40,p,false);
    poll_once(m,q,r,5,0,120,p,false);
    answer(r[0],true,1);
    answer(r[1],true,2);
    answer(r[2],true,2);
    answer(r[3],true,3);
    CHECK(poll_once(m,q+4,r+4,1,93,121,p,false).delay_ns == 72);
    CHECK(poll_once(m,q+4,r+4,2,93,182,p,false).delay_ns == 11);
    for (size_t i=4; i<8; ++i)
        untouched(r[i]);
    CHECK(poll_once(m,q+4,r+4,2,93,183,p,true).trigger == CM_DRAIN);
    answer(r[4],true,3);
    answer(r[5],true,4);
    untouched(r[6]);
    untouched(r[7]);
    size_t word = 0;
    CHECK(cm_get(m,8,&word) && word == 4);
    cm_destroy(m);
}

#ifdef AUDIT
static void allocation_failure(size_t fail)
{
    CMap *m = cm_create(1);
    CHECK(m);
    CMRequest q[] = {{2,70,true},{2,91,false},{2,72,true},{2,93,false}};
    CMResult r[] = {guard,guard,guard,guard,guard};
    fail_at = fail;
    poll_once(m,q,r,4,0,1,(CMPolicy){8,1000},true);
    CHECK(!fail_at);
    answer(r[0],false,70);
    answer(r[1],false,91);
    answer(r[2],true,72);
    answer(r[3],true,72);
    untouched(r[4]);
    cm_destroy(m);
}
#endif

typedef struct {
    CMap *map;
    size_t owner;
    CMPolicy policy;
    size_t triggers[6], items, backlog, pairs, late;
} Lane;

static size_t private_key(size_t owner, size_t b)
{
    return 1 + owner * BLOCKS + b;
}

/* Each block contends on SIZE_MAX and grows the map with one new key.
   Reading that key before insertion catches execution beyond a prior prefix. */
static CMRequest request(size_t id, size_t i)
{
    const size_t k = private_key(id,i/STRIDE);
    switch (i%STRIDE) {
    case 0: return (CMRequest){SIZE_MAX,k,true};
    case 1: return (CMRequest){SIZE_MAX,0,false};
    case 2: return (CMRequest){k,k+101,false};
    case 3: return (CMRequest){k,0,true};
    case 4: return (CMRequest){k,SIZE_MAX,false};
    case 5: return (CMRequest){k,SIZE_MAX-k,true};
    case 6: return (CMRequest){k,0,false};
    case 7: return (CMRequest){0,k,true};
    case 8: return (CMRequest){0,k+201,false};
    case 9: return (CMRequest){SIZE_MAX-1,k,false};
    case 10: return (CMRequest){k-(i>=STRIDE),0,false};
    default: return (CMRequest){k,1,false};
    }
}

static void verify(size_t id, size_t i, size_t head, CMRequest q, CMResult r)
{
    CMRequest original = request(id,i);
    CHECK(q.key == original.key && q.value == original.value && q.put == original.put);
    switch (i%STRIDE) {
    case 1:
        /* A competing writer can intervene only across two dispatch calls. */
        CHECK(r.ok && r.value > 0 && r.value <= BLOCKS*OWNERS);
        if ((r.value-1)/BLOCKS == id || i != head)
            CHECK(r.value == private_key(id,i/STRIDE));
        break;
    case 2: case 7: case 8: case 9: answer(r,false,q.value); break;
    case 4: answer(r,true,0); break;
    case 6: case 10: case 11: answer(r,true,SIZE_MAX-q.key); break;
    default: answer(r,true,q.value); break;
    }
}

static void *worker(void *arg)
{
    Lane *lane = arg;
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    CMRequest q[N];
    CMResult storage[N+2], *r = storage+1;
    uint64_t arrival[N];
    const size_t bursts[] = {141,1,4,17,93,3,29,2};
    size_t used = 0;
    uint64_t clock = 0;
    for (size_t j=0; used<N; ++j) {
        size_t n = bursts[j%8];
        if (N-used <= 180)
            n = N-used;
        for (size_t k=0; k<n; ++k)
            arrival[used++] = clock;
        clock += 19 + (j%3)*137;
    }
    for (size_t i=0; i<N; ++i)
        q[i] = request(lane->owner,i);
    for (size_t i=0; i<N+2; ++i)
        storage[i] = guard;

    meet();
#ifdef AUDIT
    rendezvous = true;
#endif
    uint64_t now = 0;
    size_t tail = 0;
    while (lane->items < N) {
        const size_t head = lane->items;
        while (tail < N && arrival[tail] <= now)
            ++tail;
        size_t ready = tail-head;
        if (ready > lane->backlog)
            lane->backlog = ready;
        CMDecision d = poll_once(lane->map,q+head,r+head,ready,
                                 arrival[head],now,lane->policy,tail==N);
        ++lane->triggers[d.trigger];
        for (size_t i=head; i<head+d.take; ++i) {
            CHECK(arrival[i] <= now);
            verify(lane->owner,i,head,q[i],r[i]);
            lane->pairs += i%STRIDE == 1 && i != head;
        }
        lane->items += d.take;
        untouched(storage[0]);
        for (size_t i=lane->items; i<=tail; ++i)
            untouched(r[i]);
        if (d.take) {
            now += 3 + d.take/4; /* Logical service time, no elapsed-time claim. */
        } else {
            CHECK(tail < N);
            uint64_t next = arrival[tail];
            if (d.trigger == CM_WAIT && d.delay_ns < next-now) {
                next = now + d.delay_ns;
                if (head%2) {
                    next += 7; /* Deliberate late poll never resets the age. */
                    ++lane->late;
                }
            }
            CHECK(next > now);
            now = next;
        }
    }
    for (size_t i=0; i<N; ++i)
        verify(lane->owner,i,i,q[i],r[i]);
    return NULL;
}

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    boundaries();
    early_stop();
#ifdef AUDIT
    allocation_failure(1);
    allocation_failure(2);
#endif
    size_t total[6] = {0}, pairs=0, backlog=0, late=0;
    const uint64_t ages[] = {0,11,149,UINT64_MAX};
    for (size_t trial=0; trial<ROUNDS; ++trial) {
        CMap *map = cm_create((size_t)1<<(trial%9));
        CHECK(map && !pthread_barrier_init(&gate,NULL,OWNERS));
        Lane lanes[OWNERS] = {0};
        pthread_t threads[OWNERS];
        for (size_t id=0; id<OWNERS; ++id) {
            Lane *l = &lanes[id];
            l->map = map;
            l->owner = id;
            l->policy = (CMPolicy){1+((trial+id*16)%64),ages[id]};
            CHECK(!pthread_create(&threads[id],NULL,worker,l));
        }
        for (size_t id=0; id<OWNERS; ++id) {
            CHECK(!pthread_join(threads[id],NULL));
            Lane *l = &lanes[id];
            CHECK(l->items == N && l->backlog > 64);
            if (l->backlog > backlog)
                backlog = l->backlog;
            pairs += l->pairs;
            late += l->late;
            for (int j=0; j<6; ++j)
                total[j] += l->triggers[j];
        }
        CHECK(!pthread_barrier_destroy(&gate));
        for (size_t k=1; k<=OWNERS*BLOCKS; ++k) {
            size_t value = 0;
            CHECK(cm_get(map,k,&value) && value == SIZE_MAX-k);
        }
        size_t shared = 0;
        CHECK(cm_get(map,SIZE_MAX,&shared) && shared >= BLOCKS && shared <= OWNERS*BLOCKS
              && shared % BLOCKS == 0);
        cm_destroy(map);
    }
    CHECK(!total[CM_INVALID] && total[CM_IDLE] && total[CM_WAIT] && total[CM_FULL] &&
          total[CM_AGE] && total[CM_DRAIN] && late && pairs);
    printf("{\"maps\":%d,\"owners_joined\":%d,\"items\":%d,\"private_keys\":%d,"
           "\"idle\":%zu,\"wait\":%zu,\"full\":%zu,\"age\":%zu,\"drain\":%zu,"
           "\"max_backlog\":%zu,\"late_wakeups\":%zu,\"contended_pairs_in_one_prefix\":%zu}\n",
           ROUNDS,ROUNDS*OWNERS,ROUNDS*OWNERS*N,ROUNDS*OWNERS*BLOCKS,
           total[CM_IDLE],total[CM_WAIT],total[CM_FULL],total[CM_AGE],total[CM_DRAIN],
           backlog,late,pairs);
    return 0;
}
