/* One planar stream on a host with independent per-group sources and sinks.
   Each dedicated thread owns the same channels for the entire run. All
   groups receive identical block boundaries and advance their own clocks.
   No join per callback. These rates exclude any downstream synchronization
   needed by a cross-channel mix or a device requesting all planes at once. */
#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Up to eight startup blocks, then a full 3-bank x 5-clock cycle. */
enum { BANKS=3, CHECK=24 };
typedef struct {
    float *reference;
    pthread_barrier_t ready;
    unsigned channels, frames, calls;
    atomic_int go;
} run;
typedef struct {
    run *job;
    unsigned first, count;
    uint64_t finish;
    double sum;
} lane;

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static uint64_t produced(unsigned n, unsigned blocks) {
    return ((uint64_t)n*blocks*147+159)/160;
}
static void fill(float *p, unsigned first, unsigned channels, unsigned n, unsigned bank) {
    for (unsigned c=0;c<channels;c++) {
        uint32_t state=1+first+c+bank*67;
        for (unsigned j=0;j<n;j++) {
            state=state*1664525u+1013904223u;
            *p++=(float)(state>>8)*0x1p-24f-0.5f;
        }
    }
}

/* Independent one-thread, all-channel oracle. Store a fixed number of
   blocks to compare every emitted float, including startup and all phases. */
static void reference(run *r) {
    unsigned n=r->frames, ch=r->channels;
    cl48 *s=cl48_create(ch,1,CL48_HIFI,0);
    r->reference=malloc(CHECK*ch*n*sizeof(float));
    if (!s || !r->reference) abort();
    printf("hifi,%s,%u,%u,",cl48_backend(s),ch,n);
    for (unsigned b=0;b<CHECK;b++) {
        float *io=r->reference+b*ch*n, *p[CL48_MAX_CHANNELS];
        fill(io,0,ch,n,b%BANKS);
        for (unsigned c=0;c<ch;c++) p[c]=io+c*n;
        if (cl48_planar(s,p,n)!=produced(n,b+1)-produced(n,b)) abort();
    }
    cl48_destroy(s);
}
static void *process(void *arg) {
    lane *l=arg;
    run *r=l->job;
    unsigned n=r->frames, words=n*l->count;
    cl48 *s=cl48_create(l->count,1,CL48_HIFI,0);
    float *data=malloc((1+BANKS)*words*sizeof(float)), *p[CL48_MAX_CHANNELS];
    if (!s || !data) abort();
    for (unsigned c=0;c<l->count;c++) p[c]=data+c*n;
    for (unsigned i=0;i<BANKS;i++) fill(data+(1+i)*words,l->first,l->count,n,i);
    for (unsigned b=0;b<CHECK;b++) {
        memcpy(data,data+(1+b%BANKS)*words,words*sizeof(float));
        size_t m=cl48_planar(s,p,n);
        if (m!=produced(n,b+1)-produced(n,b)) abort();
        for (unsigned c=0;c<l->count;c++) {
            const float *ref=r->reference+(b*r->channels+l->first+c)*n;
            if (memcmp(ref,p[c],m*sizeof(float))) abort();
        }
    }
    cl48_reset(s);
    double sum=0;
    uint64_t frames=0;
    pthread_barrier_wait(&r->ready);
    while (!atomic_load_explicit(&r->go,memory_order_acquire)) {}
    for (unsigned b=0;b<r->calls;b++) {
        memcpy(data,data+(1+b%BANKS)*words,words*sizeof(float));
        size_t m=cl48_planar(s,p,n);
        frames+=m;
        if (!m || m>n || frames!=produced(n,b+1)) abort();
        for (unsigned c=0;c<l->count;c++) sum+=p[c][m-1];
    }
    l->finish=now();
    l->sum=sum;
    free(data);
    cl48_destroy(s);
    return NULL;
}

static void measure(unsigned ch, unsigned n, unsigned threads, unsigned samples) {
    run r={.channels=ch,.frames=n,.calls=samples/(n*ch)};
    pthread_t tid[4];
    lane lanes[4];
    reference(&r);
    atomic_init(&r.go,0);
    if (pthread_barrier_init(&r.ready,NULL,threads+1)) abort();
    for (unsigned k=0;k<threads;k++) {
        lanes[k]=(lane){.job=&r,.first=k*ch/threads,.count=ch/threads};
        if (pthread_create(&tid[k],NULL,process,&lanes[k])) abort();
    }
    pthread_barrier_wait(&r.ready);
    uint64_t start=now(), end=start;
    atomic_store_explicit(&r.go,1,memory_order_release);
    double sum=0;
    for (unsigned k=0;k<threads;k++) {
        if (pthread_join(tid[k],NULL)) abort();
        if (end<lanes[k].finish) end=lanes[k].finish;
        sum+=lanes[k].sum;
    }
    double elapsed=(double)(end-start);
    printf("%u,%u,%.3f,%.3f,%.10g\n",threads,r.calls,
           (double)n*r.calls*1e9/(48000*elapsed),produced(n,r.calls)*ch*1e3/elapsed,sum);
    fflush(stdout);
    pthread_barrier_destroy(&r.ready);
    free(r.reference);
}

int main(int argc, char **argv) {
    int quick=argc==2 && !strcmp(argv[1],"--quick");
    if (argc>1 && !quick) { fputs("usage: lanes [--quick]\n",stderr); return 2; }
    puts("quality,kernel,channels,frames,threads,calls,wall_x_realtime,wall_Msamples_s,checksum");
    for (unsigned ch=8;ch<=32;ch*=4)
        for (unsigned n=32;n<=512;n*=4)
            for (unsigned threads=1;threads<=4;threads*=2)
                measure(ch,n,threads,quick?1u<<17:1u<<24);
    return 0;
}
