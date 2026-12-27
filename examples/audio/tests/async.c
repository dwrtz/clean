#define _POSIX_C_SOURCE 200809L
#include "cl48_async.h"
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); abort(); } } while (0)
#define UNIT (UINT64_C(147)<<32)
#define NOM (UINT64_C(160)<<32)
extern void cl48_async_test_wrap(cl48_async *,uint32_t);
static atomic_int stall, seen;
void cl48_test_hook(unsigned rank) {
    if (rank==0 && atomic_load(&stall)) {
        atomic_store(&seen,1);
        while (atomic_load(&stall)) sched_yield();
        atomic_store(&seen,2);
    }
}
static void random_input(float *p, size_t n, unsigned seed) {
    for (size_t i=0;i<n;i++) {
        seed=1664525u*seed+1013904223u;
        p[i]=(seed>>8)*0x1p-24f-.5f;
    }
}
static void invalid(void) {
    cl48_async_config cfg=cl48_async_defaults(2);
#define BAD(field,val) do { cl48_async_config c=cfg; c.field=(val); CHECK(!cl48_async_create(&c)); } while(0)
    BAD(channels,0); BAD(channels,65); BAD(threads,0); BAD(threads,33); BAD(quality,3);
    BAD(capacity,0); BAD(capacity,260); BAD(capacity,1u<<21); BAD(target,34);
    BAD(target,256); BAD(max_pull,0); BAD(max_pull,4097); BAD(max_ppm,-1);
    BAD(max_ppm,2001); BAD(max_ppm,NAN); BAD(slew_ppm_s,0); BAD(filter_s,INFINITY);
    BAD(kp,-1); BAD(ki,NAN); BAD(flags,0xFFFF); BAD(flags,CL48_AVX2|CL48_SCALAR);
#undef BAD
    CHECK(!cl48_async_create(NULL));
    cl48_async_reset(NULL); cl48_async_destroy(NULL);
    cl48_async *s=cl48_async_create(&cfg);
    CHECK(s && cl48_async_backend(s) && cl48_async_bytes(s)>0);
    float x[128]={17}, *bad[]={x,NULL};
    const float *badin[]={x,NULL};
    CHECK(cl48_async_push(s,NULL,0)==0 && cl48_async_push(s,NULL,1)==CL48_ERROR);
    CHECK(cl48_async_pull(s,NULL,0)==CL48_ASYNC_PRIMING);
    CHECK(cl48_async_push(s,x,257)==CL48_ERROR);
    CHECK(cl48_async_push_planar(s,badin,1)==CL48_ERROR);
    CHECK(cl48_async_pull(s,x,33)==CL48_ASYNC_INVALID);
    CHECK(cl48_async_pull(s,NULL,1)==CL48_ASYNC_INVALID);
    CHECK(cl48_async_pull_planar(s,bad,1)==CL48_ASYNC_INVALID && x[0]==17);
    CHECK(!cl48_async_status(s).concealed);
    cl48_async_destroy(s);
}

static void faults(void) {
    cl48_async_config cfg=cl48_async_defaults(1);
    cfg.max_pull=16; cfg.capacity=64; cfg.target=32;
    cl48_async *s=cl48_async_create(&cfg);
    CHECK(s);
    cl48_async_test_wrap(s,UINT32_MAX-4);
    float in[64], out[16];
    for (size_t i=0;i<64;i++) in[i]=1.0f;
    CHECK(cl48_async_push(s,in,31)==31);
    CHECK(cl48_async_pull(s,out,16)==CL48_ASYNC_PRIMING);
    for (unsigned i=0;i<16;i++) CHECK(!out[i]);
    CHECK(cl48_async_push(s,in,1)==1 && cl48_async_pull(s,out,16)==CL48_ASYNC_AUDIO);
    float last=out[15];
    CHECK(last>.95f);
    CHECK(cl48_async_pull(s,out,16)==CL48_ASYNC_UNDERRUN);
    CHECK(out[0]==last*(15.0f/16) && out[15]==0);
    cl48_async_stats z=cl48_async_status(s);
    CHECK(z.underruns==1 && z.discarded==15 && !z.after && !z.playing && !z.phase);
    CHECK(cl48_async_push(s,in,64)==64);
    CHECK(!cl48_async_push(s,in,1) && !cl48_async_push(s,in,32));
    CHECK(cl48_async_pull(s,out,16)==CL48_ASYNC_OVERRUN);
    z=cl48_async_status(s);
    CHECK(z.rejected==33 && z.discarded==79 && z.overruns==1 && z.before==64);
    CHECK(cl48_async_push(s,in,56)==56);
    for (unsigned j=0;j<3;j++) {
        CHECK(cl48_async_pull(s,out,16)==CL48_ASYNC_AUDIO);
        CHECK(fabs(out[15]-(j==0?.5:1.0))<.025);
    }
    cl48_async_reset(s); z=cl48_async_status(s);
    CHECK(!z.playing && !z.rendered && !z.underruns && !z.overruns && !z.rejected);
    cl48_async_destroy(s);
}

/* All backends and worker counts must preserve the timeline through
   occupancy changes, including at fractional phases and ring splits. */
static void layouts(unsigned ch,unsigned q,unsigned workers,unsigned flags,unsigned block,int sign) {
    cl48_async_config cfg=cl48_async_defaults(ch);
    cfg.max_ppm=2000; cfg.filter_s=0; cfg.slew_ppm_s=1e7; cfg.kp=1e5; cfg.ki=0;
    cfg.quality=(cl48_quality)q; cfg.flags=flags;
    cfg.max_pull=block; cfg.capacity=16384; cfg.target=6000;
    cl48_async *a=cl48_async_create(&cfg);
    cfg.threads=workers;
    cl48_async *b=cl48_async_create(&cfg);
    CHECK(a && b);
    cl48_async_test_wrap(b,UINT32_MAX-6011);
    float *data=malloc(7000*ch*sizeof(float)), *plan=malloc(7000*ch*sizeof(float));
    CHECK(data && plan);
    const float *in[CL48_MAX_CHANNELS]; float *out[CL48_MAX_CHANNELS];
    for (unsigned c=0;c<ch;c++) in[c]=out[c]=plan+7000*c;
    for (unsigned k=0;k<42;k++) {
        cl48_async_stats old=cl48_async_status(a);
        unsigned goal=k==0 ? 6000 : (unsigned)(6000+sign*3);
        unsigned n=old.after>=goal?0:goal-old.after;
        unsigned m=k%7==6 ? 1 : block-(k%5 && block>1 ? 1:0);
        random_input(data,n*ch,k+22);
        for (unsigned c=0;c<ch;c++)
            for (unsigned i=0;i<n;i++) out[c][i]=data[i*ch+c];
        CHECK(cl48_async_push(a,data,n)==n && cl48_async_push_planar(b,in,n)==n);
        /* Reuse capture storage for playback. Only the requested prefix may change. */
        data[m*ch]=313; for (unsigned c=0;c<ch;c++) out[c][m]=317;
        CHECK(cl48_async_pull(a,data,m)==CL48_ASYNC_AUDIO);
        CHECK(cl48_async_pull_planar(b,out,m)==CL48_ASYNC_AUDIO);
        CHECK(data[m*ch]==313);
        for (unsigned c=0;c<ch;c++) {
            CHECK(out[c][m]==317);
            for (unsigned i=0;i<m;i++) CHECK(!memcmp(out[c]+i,data+i*ch+c,sizeof(float)));
        }
        cl48_async_stats x=cl48_async_status(a), y=cl48_async_status(b);
        CHECK(x.after==y.after && x.phase==y.phase && x.step==y.step && x.ppm==y.ppm);
        CHECK(x.phase<UNIT && old.phase+m*x.step==(x.consumed-old.consumed)*UNIT+x.phase);
        if (k==1 && block>=32) CHECK(x.ppm==sign*2000);
    }
    if (ch>=7 && block>=257) CHECK(cl48_async_status(b).helpers.dispatched>0);
    free(plan); free(data);
    cl48_async_destroy(a); cl48_async_destroy(b);
}
static void stalled(unsigned flags) {
    cl48_async_config c=cl48_async_defaults(8);
    c.threads=2; c.flags=flags; c.max_pull=128; c.target=160;
    cl48_async *s=cl48_async_create(&c);
    c.threads=1;
    cl48_async *a=cl48_async_create(&c);
    CHECK(s && a);
    float x[8*256], y[8*256];
    atomic_store(&seen,0); atomic_store(&stall,1);
    for (unsigned j=0;j<160;j++) {
        if (j==1) {
            while (!atomic_load(&seen)) sched_yield();
            CHECK(cl48_async_status(s).helpers.recomputed==1);
            cl48_async_reset(s); cl48_async_reset(a);
        }
        if (j==2) {
            CHECK(cl48_async_status(s).helpers.busy==1);
            atomic_store(&stall,0);
            while (atomic_load(&seen)!=2) sched_yield();
        }
        unsigned n=178-cl48_async_status(a).after;
        random_input(x,n*8,j);
        CHECK(cl48_async_push(s,x,n)==n && cl48_async_push(a,x,n)==n);
        CHECK(!cl48_async_pull(s,x,128) && !cl48_async_pull(a,y,128));
        CHECK(!memcmp(x,y,8*128*sizeof(float)));
    }
    CHECK(cl48_async_status(s).helpers.dispatched);
    cl48_async_destroy(s); cl48_async_destroy(a);
}

/* Compare a true concurrent producer and consumer to the independent
   fixed-rate API. Driver limits lead to four packets only in this test. */
enum { BLOCKS=4096 };
typedef struct { cl48_async *s; atomic_uint published,returned; } shared;
static void *capture(void *arg) {
    shared *q=arg;
    float data[320];
    for (unsigned b=0;b<BLOCKS;b++) {
        while (b>=atomic_load(&q->returned)+4) sched_yield();
        random_input(data,320,b);
        CHECK(cl48_async_push(q->s,data,160)==160);
        atomic_store(&q->published,b+1);
    }
    return NULL;
}
static void concurrent(void) {
    cl48_async_config c=cl48_async_defaults(2);
    c.max_ppm=0; c.max_pull=147; c.capacity=1024; c.target=160;
    c.threads=2; c.flags=CL48_SPIN;
    cl48 *fixed=cl48_create(2,1,CL48_HIFI,0);
    shared q={.s=cl48_async_create(&c)};
    CHECK(fixed && q.s);
    cl48_async_test_wrap(q.s,UINT32_MAX-137);
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,capture,&q));
    float ref[320], x[294];
    for (unsigned b=0;b<BLOCKS;b++) {
        random_input(ref,320,b);
        CHECK(cl48_interleaved(fixed,ref,160)==147);
        while (atomic_load(&q.published)<=b) sched_yield();
        CHECK(cl48_async_pull(q.s,x,147)==CL48_ASYNC_AUDIO);
        atomic_store(&q.returned,b+1);
        CHECK(!memcmp(x,ref,sizeof(x)));
    }
    CHECK(!pthread_join(t,NULL));
    cl48_async_stats z=cl48_async_status(q.s);
    CHECK(!z.overruns && !z.underruns && !z.phase && z.consumed==160*BLOCKS);
    cl48_destroy(fixed); cl48_async_destroy(q.s);
}

/* Uncoordinated endpoints stress full/empty transitions, including
   writes rejected concurrently with a discontinuity acknowledgement. */
static void *flood(void *arg) {
    shared *q=arg;
    float x[63*2];
    for (unsigned b=0;b<60000;b++) {
        unsigned n=1+(b*37)%63;
        random_input(x,2*n,b);
        size_t m=cl48_async_push(q->s,x,n);
        CHECK(m==0 || m==n);
        atomic_fetch_add(&q->published,n);
        if (!(b%100)) sched_yield();
    }
    atomic_store(&q->returned,1);
    return NULL;
}
static void stress(void) {
    cl48_async_config c=cl48_async_defaults(2);
    shared q={.s=cl48_async_create(&c)};
    CHECK(q.s);
    cl48_async_test_wrap(q.s,UINT32_MAX-17);
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,flood,&q));
    float x[64];
    while (!atomic_load(&q.returned)) {
        cl48_async_result v=cl48_async_pull(q.s,x,32);
        CHECK(v>=0);
        for (unsigned j=0;j<64;j++) CHECK(isfinite(x[j]));
        cl48_async_stats z=cl48_async_status(q.s);
        CHECK(z.before<=c.capacity && z.after<=z.before);
        if (v==CL48_ASYNC_PRIMING) sched_yield();
    }
    CHECK(!pthread_join(t,NULL));
    CHECK(cl48_async_pull(q.s,x,32)>=0);
    cl48_async_stats z=cl48_async_status(q.s);
    CHECK(z.rejected+z.after+z.consumed+z.discarded==atomic_load(&q.published));
    cl48_async_destroy(q.s);
}

int main(void) {
    alarm(180);
    invalid(); faults();
    puts("PASS ASRC configuration, partial priming, wrap, xrun, ramp and reset");
    for (unsigned q=0;q<3;q++) {
        layouts(7,q,4,CL48_SPIN,257,1);
        layouts(9,q,3,0,4096,-1);
        layouts(3,q,2,CL48_SCALAR|CL48_SPIN,32,-1);
    }
    layouts(64,CL48_FAST,4,CL48_SPIN,257,-1);
    layouts(1,CL48_HIFI,3,CL48_SPIN,1,1);
    puts("PASS ASRC variable phases, ±2000 ppm, helper and layout parity, reused buffers");
    stalled(0); stalled(CL48_SPIN);
    puts("PASS ASRC worker stalled during reset and recovery");
    concurrent(); stress();
    puts("PASS SPSC dual-thread nominal equivalence and concurrent overrun accounting");
    return 0;
}
