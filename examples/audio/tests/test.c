#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <math.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); abort(); } } while(0)

static atomic_int stall, entered;
void cl48_test_hook(unsigned rank) {
    if (!rank && atomic_load(&stall)) {
        atomic_store(&entered,1);
        while (atomic_load(&stall)) sched_yield();
        atomic_store(&entered,2);
    }
}

static float *samples(size_t n) {
    float *p=malloc(n*sizeof(float));
    CHECK(p!=NULL);
    return p;
}
static unsigned seed=1;
static unsigned next_value(void) {
    seed=1664525u*seed+1013904223u;
    return seed;
}
static void fill(float *x, size_t n) {
    for (size_t i=0;i<n;i++) x[i]=(next_value()>>8)*0x1p-23f-1.0f;
}

static void boundaries(void) {
    CHECK(!cl48_create(0,1,0,0) && !cl48_create(65,1,0,0));
    CHECK(!cl48_create(1,0,0,0) && !cl48_create(1,33,0,0));
    CHECK(!cl48_create(1,1,3,0) && !cl48_create(1,1,(cl48_quality)-1,0));
    CHECK(!cl48_create(1,1,0,CL48_SCALAR|CL48_AVX2));
    CHECK(!cl48_create(1,1,0,~0u));
    cl48_destroy(NULL);
    cl48_reset(NULL);
    CHECK(!cl48_taps(NULL) && !cl48_backend(NULL) && !cl48_bytes(NULL));
    CHECK(cl48_planar(NULL,NULL,0)==CL48_ERROR);
    CHECK(cl48_predict(NULL,0)==CL48_ERROR);
    cl48 *s=cl48_create(2,1,CL48_HIFI,0);
    CHECK(s && cl48_bytes(s)>0 && cl48_taps(s)==144);
    CHECK(cl48_interleaved(s,NULL,1)==CL48_ERROR);
    CHECK(cl48_interleaved(s,NULL,0)==0 && cl48_planar(s,NULL,0)==0);
    float pair[2]={1,-1}, *bad[2]={pair,NULL};
    CHECK(cl48_planar(s,bad,1)==CL48_ERROR && pair[0]==1);
    CHECK(cl48_planar(s,NULL,1)==CL48_ERROR);
    CHECK(cl48_interleaved(s,pair,SIZE_MAX)==CL48_ERROR);
    CHECK(cl48_predict(s,SIZE_MAX/8+1)==CL48_ERROR);
    size_t big=SIZE_MAX/8;
    for (unsigned i=0;i<160;i++) {
        size_t base=(147*i+159)/160;
        unsigned carry=160*base-147*i;
        for (unsigned n=0;n<1024;n++)
            CHECK(cl48_predict(s,n)==(147*(n+i)+159)/160-base);
        CHECK(cl48_predict(s,big)==147*(big/160)+(147*(big%160)+159-carry)/160);
        if (sizeof(size_t)>4)
            CHECK(cl48_predict(s,UINT64_C(48000)*86400)==UINT64_C(44100)*86400);
        pair[0]=0; pair[1]=0;
        size_t m=cl48_interleaved(s,pair,1);
        CHECK(m==(147*(i+1)+159)/160-base);
        CHECK(pair[0]==0 && pair[1]==0);
    }
    CHECK(cl48_predict(s,160)==147);
    cl48_destroy(s);
}

/* One call is the reference. Switch layouts midstream on every other
   call, with unaligned starts, one-frame blocks and protected suffixes. */
static void compare(unsigned C, unsigned W, unsigned q, unsigned flags, unsigned N) {
    cl48 *s=cl48_create(C,W,(cl48_quality)q,flags);
    CHECK(s);
    cl48 *a=cl48_create(C,1,(cl48_quality)q,flags&~CL48_SPIN);
    CHECK(a);
    size_t words=(size_t)N*C;
    float *x=samples(words), *ref=samples(words), *store=samples((N+2)*C);
    fill(x,words);
    memcpy(ref,x,words*sizeof(float));
    size_t total=cl48_interleaved(a,ref,N);
    CHECK(total==(N*147+159)/160);
    CHECK(!memcmp(ref+total*C,x+total*C,(N-total)*C*sizeof(float)));
    cl48_destroy(a);
    const unsigned partitions[]={0,1,1,2,13,32,63,64,127,128,159,160,161,511,512,513,1023,2049};
    for (unsigned repeat=0;repeat<2;repeat++) {
        cl48_reset(s);
        size_t read=0, written=0;
        for (unsigned step=0;read<N;step++) {
            unsigned n=step<sizeof(partitions)/sizeof(*partitions) ? partitions[step] : next_value()%1500+1;
            if (n>N-read) n=(unsigned)(N-read);
            size_t m=cl48_predict(s,n);
            CHECK(m<=n && m+written==((read+n)*147+159)/160);
            float *start=x+read*C, *expect=ref+written*C;
            if ((step+repeat)&1) {
                float *io=store+1;
                io[-1]=io[n*C]=123.0f;
                memcpy(io,start,n*C*sizeof(float));
                CHECK(cl48_interleaved(s,io,n)==m);
                CHECK(!memcmp(io,expect,m*C*sizeof(float)));
                CHECK(!memcmp(io+m*C,start+m*C,(n-m)*C*sizeof(float)));
                CHECK(io[-1]==123.0f && io[n*C]==123.0f);
            } else {
                float *p[CL48_MAX_CHANNELS];
                for (unsigned c=0;c<C;c++) {
                    p[c]=store+c*(n+2)+1;
                    p[c][-1]=p[c][n]=123.0f;
                    for (unsigned k=0;k<n;k++) p[c][k]=start[k*C+c];
                }
                CHECK(cl48_planar(s,p,n)==m);
                for (unsigned c=0;c<C;c++) {
                    CHECK(p[c][-1]==123.0f && p[c][n]==123.0f);
                    for (unsigned k=0;k<n;k++)
                        CHECK(!memcmp(p[c]+k,(k<m ? expect : start)+k*C+c,sizeof(float)));
                }
            }
            read+=n;
            written+=m;
        }
        CHECK(written==total);
        cl48_stats z=cl48_counters(s);
        CHECK(z.dispatched==z.completed+z.recomputed);
        CHECK(z.used_samples<=z.offered_samples && z.offered_samples<=total*C);
        CHECK(z.used_samples>=z.completed);
        if (W==1) CHECK(z.dispatched==0 && z.busy==0);
        if (W>1 && C>=8 && W<=4) {
            /* Every slot starts idle. Reset clears counters but leaves
               unfinished jobs busy, possibly for the entire second pass. */
            if (!repeat) CHECK(z.dispatched>=W-1);
            else CHECK(z.dispatched+z.busy>=W-1);
        }
    }
    cl48_destroy(s);
    free(x); free(ref); free(store);
}

static void wait_for(int value) {
    struct timespec d={0,1000000};
    for (int k=0;k<2000 && atomic_load(&entered)!=value;k++) nanosleep(&d,NULL);
    CHECK(atomic_load(&entered)==value);
}

static void stalled(unsigned flags) {
    enum { C=8, N=512 };
    float x[C*N], y[C*N];
    cl48 *s=cl48_create(C,2,CL48_HIFI,flags), *a=cl48_create(C,1,CL48_HIFI,0);
    CHECK(s && a);
    atomic_store(&entered,0);
    atomic_store(&stall,1);
    for (unsigned i=0;i<80;i++) {
        if (i==1) {
            wait_for(1);
            cl48_stats z=cl48_counters(s);
            CHECK(z.dispatched==1 && z.recomputed==1 && z.completed==0);
        }
        if (i==2) {
            CHECK(cl48_counters(s).busy==1);
            cl48_reset(s); cl48_reset(a);
        }
        if (i==3) {
            CHECK(cl48_counters(s).busy==1 && cl48_counters(s).completed==0);
            atomic_store(&stall,0);
            wait_for(2);
        }
        fill(x,C*N); memcpy(y,x,sizeof(x));
        CHECK(cl48_interleaved(s,x,N)==cl48_interleaved(a,y,N));
        CHECK(!memcmp(x,y,sizeof(x)));
    }
    CHECK(cl48_counters(s).dispatched>0);
    cl48_destroy(s); cl48_destroy(a);
}

int main(void) {
    boundaries();
    puts("PASS invalid inputs, predictions and all 160 cursor residues");
    for (unsigned q=0;q<=CL48_LINEAR;q++) {
        compare(1,1,q,CL48_SCALAR,8291);
        compare(2,1,q,0,48000);
        compare(1,3,q,CL48_SPIN,11213);
        compare(2,2,q,CL48_SPIN,11213);
        compare(12,4,q,0,41029);
        compare(13,4,q,CL48_SPIN,19087);
        compare(64,4,q,CL48_SPIN,7777);
    }
    compare(17,5,CL48_HIFI,CL48_SPIN,32123);
    compare(64,32,CL48_HIFI,0,4333);
    compare(31,3,CL48_FAST,CL48_SCALAR|CL48_SPIN,7200);
    for (unsigned isa=CL48_AVX2;isa<=CL48_AVX512;isa*=2) {
        cl48 *probe=cl48_create(1,1,0,isa);
        if (!probe) continue;
        printf("PASS available kernel %s\n",cl48_backend(probe));
        cl48_destroy(probe);
        for (unsigned q=0;q<=CL48_LINEAR;q++) compare(7,3,q,isa|CL48_SPIN,10753);
    }
#if defined(__x86_64__)
    unsigned csr=_mm_getcsr();
    cl48 *ftz=cl48_create(1,1,CL48_FAST,CL48_FTZ);
    CHECK(ftz);
    float tiny[160];
    for (unsigned i=0;i<160;i++) tiny[i]=0x1p-144f;
    CHECK(cl48_interleaved(ftz,tiny,160)==147);
    CHECK(_mm_getcsr()==csr);
    for (unsigned i=0;i<147;i++) CHECK(tiny[i]==0);
    cl48_destroy(ftz);
#endif
    puts("PASS bitwise chunk, layout, in-place guards, reset and multicore parity");
    stalled(0);
    stalled(CL48_SPIN);
    puts("PASS forced late helper, busy slot, reset while stalled and recovery");
    return 0;
}
