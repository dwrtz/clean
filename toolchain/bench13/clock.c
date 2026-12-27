#define _GNU_SOURCE
#include <stdint.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "clock.c:%d %s\n", __LINE__, #expr); abort(); } } while (0)
enum { WORKERS = 2, MAX = 131072 };
typedef struct {
    uint64_t start, end;
    unsigned count;
    unsigned trigger;
} Completion;
typedef struct {
    _Alignas(64) pthread_t id;
    int cpu;
    unsigned offset, logs;
} Worker;
static uint64_t due[MAX], lat[MAX], temp[MAX];
static Completion logbook[MAX];
static Worker workers[WORKERS];
static pthread_barrier_t gate;
static unsigned total;
static uint64_t origin;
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
        const uint64_t base=origin;
        while (i<end) {
            uint64_t clock=now();
            if (clock < base+due[i]) continue;
            uint64_t t=clock-base;
            /* Immediate completion. No requests, map or batch operations. */
            unsigned take=1, trigger=0;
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

static void run(void) {
    total=MAX;
    for (unsigned k=0;k<WORKERS;++k) {
        unsigned base=k*(total/WORKERS);
        workers[k].offset=base;
        for (unsigned j=0;j<total/WORKERS;++j) {
            unsigned i=base+j;
            due[i]=(uint64_t)(j*WORKERS+k)*1000;
            logbook[i]=(Completion){0};
        }
    }
    origin=now()+200000;
    sync_gate();
    sync_gate();
    unsigned unfinished=0;
    for (unsigned k=0;k<WORKERS;++k) {
        const Worker *w=&workers[k];
        CHECK(w->logs==total/WORKERS);
        uint64_t prior=0;
        for (unsigned j=0;j<w->logs;++j) {
            unsigned i=w->offset+j;
            Completion r=logbook[i];
            CHECK(r.start>=due[i] && r.start>=prior && r.end>=r.start && r.count==1);
            prior=r.end;
            lat[i]=r.end-due[i];
            unfinished+=r.end>(uint64_t)total*1000;
        }
    }
    sort(lat,total);
    CHECK(fwrite(&unfinished,sizeof unfinished,1,stdout)==1);
    CHECK(fwrite(lat,sizeof *lat,total,stdout)==total);
    CHECK(!fflush(stdout));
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
    CHECK(!pthread_barrier_init(&gate,NULL,WORKERS+1));
    for (unsigned j=0;j<WORKERS;++j) {
        workers[j].cpu=cpus[j];
        CHECK(!pthread_create(&workers[j].id,NULL,worker,workers+j));
    }
    for (unsigned j=0;j<28;++j) run();
    total=0;
    sync_gate();
    for (unsigned i=0;i<WORKERS;++i) CHECK(!pthread_join(workers[i].id,NULL));
    CHECK(!pthread_barrier_destroy(&gate));
    return 0;
}
