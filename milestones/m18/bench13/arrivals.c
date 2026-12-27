#define _GNU_SOURCE
#include "dispatch.h"
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "arrivals.c:%d %s\n", __LINE__, #expr); abort(); } } while (0)
enum { WORKERS = 2, MAX = 131072, KEYS = 49152, SHARDS = 16 };
enum { SCALAR, FIXED, ADAPT };
enum { LIMIT = 50000 };
typedef struct {
    uint64_t start, end;
    unsigned count;
    CMTrigger trigger;
} Completion;
typedef struct {
    _Alignas(64) pthread_t id;
    int cpu;
    unsigned offset, logs;
} Worker;
static uint64_t keys[KEYS], init[KEYS], latest[KEYS], due[MAX], lat[MAX], queued[MAX], temp[MAX];
static unsigned index_of[MAX];
static bool written[KEYS];
static CMRequest input[MAX];
static CMResult output[MAX];
static Completion logbook[MAX];
static Worker workers[WORKERS];
static pthread_barrier_t gate;
static CMap *map;
static unsigned total, method;
static uint64_t origin, window;
static CMPolicy policy;

static uint64_t mix(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
static uint64_t now(void) {
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;
}
static void pin(int cpu) {
    cpu_set_t s;
    CPU_ZERO(&s);
    CPU_SET(cpu,&s);
    CHECK(!sched_setaffinity(0,sizeof s,&s) && sched_getcpu()==cpu);
}
static void sync_gate(void) {
    int r=pthread_barrier_wait(&gate);
    CHECK(r==0 || r==PTHREAD_BARRIER_SERIAL_THREAD);
}
static void *worker(void *p) {
    Worker *w=p;
    pin(w->cpu);
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    for (;;) {
        sync_gate();
        if (!total) return NULL;
        unsigned i=w->offset, end=i+total/WORKERS;
        unsigned logs=0;
        unsigned at=i;
        const uint64_t base=origin;
        const CMPolicy pol=policy;
        CMap *shared=map;
        const unsigned mode=method;
        while (i<end) {
            uint64_t clock=now();
            if (clock < base+due[i]) continue;
            uint64_t t=clock-base;
            CMTrigger trigger=CM_IDLE;
            unsigned take;
            if (mode==SCALAR) {
                take=1;
                const CMRequest q=input[i];
                size_t v=q.value;
                bool ok=q.put ? cm_put(shared,q.key,v) : cm_get(shared,q.key,&v);
                output[i]=(CMResult){v,ok};
            } else if (mode==FIXED) {
                take=64;
                if (due[i+63]>t) continue;
                CHECK(cm_batch(shared,input+i,output+i,take));
                trigger=CM_FULL;
            } else {
                /* Admit only the currently eligible prefix. No lookahead at
                   future timestamps is used to choose a policy or sleep. */
                if (at<=i) at=i+1;
                unsigned upper=i+(unsigned)pol.cap;
                if (upper>end) upper=end;
                if (due[upper-1]<=t) at=upper;
                else while (at<upper && due[at]<=t) ++at;
                CMDecision d=cm_dispatch(shared,input+i,output+i,at-i,due[i],t,pol,false);
                if (d.trigger==CM_WAIT) {
                    CHECK(d.take==0 && at-i<pol.cap && t-due[i]<pol.age_ns &&
                          d.delay_ns==pol.age_ns-(t-due[i]));
                    continue;
                }
                CHECK(d.take>0 && d.take==at-i && d.delay_ns==0);
                take=(unsigned)d.take;
                trigger=d.trigger;
            }
            uint64_t done=now()-base;
            logbook[w->offset+logs++]=(Completion){t,done,take,trigger};
            i+=take;
        }
        CHECK(sched_getcpu()==w->cpu);
        w->logs=logs;
        sync_gate();
    }
}

/* Exact nearest-rank samples. Sort after both workers have stopped. */
static void sort(uint64_t *arr, unsigned count) {
    uint64_t high=0;
    for (unsigned i=0;i<count;++i) high|=arr[i];
    uint64_t *x=arr,*y=temp;
    for (unsigned shift=0;high;shift+=8,high>>=8) {
        unsigned pos[256]={0};
        for (unsigned i=0;i<count;++i) pos[(x[i]>>shift)&255]++;
        unsigned n=0;
        for (unsigned j=0;j<256;++j) {
            unsigned k=pos[j];
            pos[j]=n;
            n+=k;
        }
        for (unsigned i=0;i<count;++i) y[pos[(x[i]>>shift)&255]++]=x[i];
        uint64_t *z=x;
        x=y;
        y=z;
    }
    if (x!=arr) memcpy(arr,x,count*sizeof *arr);
}

static void report(void) {
    unsigned calls=0,full=0,aged=0,late=0,unfinished=0,updated=0,puts=0,hot=0;
    uint64_t last=0,first=UINT64_MAX,second=0;
    unsigned fill[65]={0};
    for (unsigned k=0;k<WORKERS;++k) {
        const Worker *w=&workers[k];
        unsigned i=w->offset,end=i+total/WORKERS;
        bool seen[KEYS]={0};
        uint64_t prior=0;
        CHECK(w->logs && w->logs<=total/WORKERS);
        uint64_t initial=logbook[i].start;
        first=initial<first ? initial:first;
        second=initial>second ? initial:second;
        for (unsigned z=0;z<w->logs;++z) {
            Completion r=logbook[w->offset+z];
            CHECK(prior<=r.start && r.start<r.end);
            prior=r.end;
            last=last<r.end ? r.end:last;
            CHECK(r.count && r.count<=policy.cap && r.count<=end-i);
            CHECK(due[i+r.count-1]<=r.start);
            if (method==SCALAR) CHECK(r.trigger==CM_IDLE && r.count==1);
            else if (r.count==policy.cap) {
                CHECK(r.trigger==CM_FULL);
                ++full;
            } else {
                CHECK(method==ADAPT && r.trigger==CM_AGE && r.start-due[i]>=policy.age_ns);
                CHECK(i+r.count==end || due[i+r.count]>r.start);
                ++aged;
            }
            ++calls;
            ++fill[r.count];
            for (unsigned j=0;j<r.count;++j,++i) {
                queued[i]=r.start-due[i];
                lat[i]=r.end-due[i];
                late+=lat[i]>LIMIT;
                unfinished+=r.end>window;
                unsigned key=index_of[i];
                hot+=key==0;
                CHECK(output[i].ok);
                if (input[i].put) {
                    ++puts;
                    CHECK(output[i].value==latest[key]);
                    seen[key]=true;
                } else if (output[i].value==latest[key]) {
                    CHECK(written[key]);
                    ++updated;
                    seen[key]=true;
                } else CHECK(!seen[key] && output[i].value==init[key]);
            }
        }
        CHECK(i==end);
    }
    uint64_t checksum=0;
    for (unsigned i=0;i<KEYS;++i) {
        size_t v=0;
        CHECK(cm_get(map,keys[i],&v));
        CHECK(v==(written[i] ? latest[i] : init[i]));
        checksum=mix(checksum^keys[i]^v);
    }
    cm_destroy(map);
    sort(lat,total);
    sort(queued,total);
    unsigned p99=(total*99+99)/100-1;
    printf("%u %u %u %u %lu %u %u %u %u %u %lu %lu %lu %lu %lu %lu %lu %lu %lu %lu",
           total,puts,hot,updated,checksum,calls,full,aged,late,unfinished,window,last,first,second,
           lat[total/2-1],lat[(total*95+99)/100-1],lat[p99],lat[(total*999+999)/1000-1],
           lat[total-1],queued[p99]);
    for (unsigned i=1;i<=64;++i) if (fill[i]) printf(" %u %u",i,fill[i]);
    CHECK(printf("\n")>0 && !fflush(stdout));
}

static void run(unsigned traffic,unsigned khz,unsigned count,unsigned mode,unsigned cap,unsigned age) {
    CHECK(traffic<=2 && khz && count && count<=MAX && count%(64*WORKERS)==0);
    CHECK(mode<=ADAPT && cap && cap<=64);
    CHECK(mode!=SCALAR || cap==1);
    CHECK(mode!=FIXED || cap==64);
    total=count;
    method=mode;
    policy=(CMPolicy){cap,age};
    window=(uint64_t)count*1000000/khz;
    map=cm_create(SHARDS);
    CHECK(map);
    for (unsigned i=0;i<KEYS;++i) CHECK(cm_put(map,keys[i],init[i]));
    memset(written,0,sizeof written);
    unsigned group=traffic==1 ? 64:1;
    for (unsigned k=0;k<WORKERS;++k) {
        unsigned base=k*(count/WORKERS);
        workers[k].offset=base;
        for (unsigned j=0;j<count/WORKERS;++j) {
            unsigned i=base+j;
            unsigned seq=(j/group*WORKERS+k)*group+j%group;
            due[i]=(uint64_t)(seq/group*group)*1000000/khz;
            unsigned idx=mix(seq+1+2*KEYS)%KEYS;
            if (traffic==2 && mix(seq+1+2*KEYS+163840)%10) idx=0;
            index_of[i]=idx;
            input[i]=(CMRequest){keys[idx],latest[idx],seq%5==0};
            if (input[i].put) written[idx]=true;
            output[i]=(CMResult){0};
            logbook[i]=(Completion){0};
        }
    }
    origin=now()+200000;
    sync_gate();
    sync_gate();
    report();
}
int main(void) {
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    int cpus[CPU_SETSIZE];
    unsigned n=0;
    for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) cpus[n++]=i;
    CHECK(n>=WORKERS+1);
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    pin(cpus[n-1]);
    for (unsigned i=0;i<KEYS;++i) {
        keys[i]=mix(i+1);
        init[i]=mix(i+1+KEYS);
        latest[i]=~init[i];
    }
    CHECK(!pthread_barrier_init(&gate,NULL,WORKERS+1));
    for (unsigned j=0;j<WORKERS;++j) {
        workers[j].cpu=cpus[j];
        CHECK(!pthread_create(&workers[j].id,NULL,worker,workers+j));
    }
    unsigned w,r,c,m,b,a;
    while (scanf("%u %u %u %u %u %u",&w,&r,&c,&m,&b,&a)==6) run(w,r,c,m,b,a);
    CHECK(feof(stdin));
    total=0;
    sync_gate();
    for (unsigned i=0;i<WORKERS;++i) CHECK(!pthread_join(workers[i].id,NULL));
    CHECK(!pthread_barrier_destroy(&gate));
    return 0;
}
