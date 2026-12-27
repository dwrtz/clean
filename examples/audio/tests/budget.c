/* Exercise the no-fault inequalities against serialized production calls.
   These schedules have no stale cursor observations or device deadlines. */
#include "cl48_async.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); exit(1); } } while (0)
#define UNIT (UINT64_C(147)<<32)
#define NOMINAL (UINT64_C(160)<<32)
extern void cl48_async_test_wrap(cl48_async *,uint32_t);
void cl48_test_hook(unsigned rank) { (void)rank; }

enum { M=32, L=64, H=47, E=49, B=160, CAP=256, TARGET=L+E+(160*M+146)/147 };
_Static_assert(B>=TARGET && B+H+E<=CAP,"invalid headroom");

static void schedule(int drift_ppm, int saturate) {
    cl48_async_config cfg=cl48_async_defaults(1);
    cfg.target=TARGET;
    cfg.capacity=CAP;
    cfg.max_pull=M;
    CHECK(cfg.max_ppm==1000);
    if (saturate) {
        cfg.filter_s=0; cfg.kp=1e5; cfg.ki=0; cfg.slew_ppm_s=1e7;
    }
    cl48_async *s=cl48_async_create(&cfg);
    CHECK(s);
    cl48_async_test_wrap(s,UINT32_MAX-200);
    float input[M]={0},output[M];
    for (unsigned n=M;n<=B;n+=M) {
        CHECK(cl48_async_push(s,input,M)==M);
        if (n<B) CHECK(cl48_async_pull(s,output,M)==CL48_ASYNC_PRIMING);
    }
    CHECK(!cl48_async_status(s).phase);

    /* Admit only complete packets. Vary their delivery relative to the
       drifting capture clock by -16 to +32 input frames, including bursts. */
    static const int jitter[]={0,32,-16,12,0,-8,24,-16};
    unsigned p=0,arrivals=0;
    int early=0,late=0,positive=0,negative=0;
    uint64_t ticks=0;
    while (p<44100) {
        unsigned m=44100-p<M ? 44100-p : M;
        unsigned nominal=p*160/147;
        int due=(int)((uint64_t)p*160*(1000000+drift_ppm)/147000000)
            +jitter[(p/M)%(sizeof jitter/sizeof *jitter)];
        while ((int)(arrivals+M)<=due) {
            arrivals+=M;
            CHECK(arrivals<=nominal+H);
            CHECK(cl48_async_push(s,input,M)==M);
        }
        CHECK(arrivals+L>=nominal);
        early|=arrivals>nominal;
        late|=arrivals<nominal;
        CHECK(cl48_async_pull(s,output,m)==CL48_ASYNC_AUDIO);
        cl48_async_stats z=cl48_async_status(s);
        uint64_t delta=(NOMINAL+999)/1000;
        CHECK(z.step<=NOMINAL+delta && NOMINAL<=z.step+delta);
        CHECK(z.before+ticks/UNIT==B+arrivals);
        positive|=z.ppm==cfg.max_ppm;
        negative|=z.ppm== -cfg.max_ppm;
        ticks+=m*z.step;
        p+=m;
        CHECK(ticks<=p*NOMINAL+E*UNIT && p*NOMINAL<=ticks+E*UNIT);
        CHECK(z.consumed==ticks/UNIT && z.phase==ticks%UNIT);
        CHECK(z.after+z.consumed==B+arrivals && z.after<=CAP);
        CHECK(z.rendered==p && z.concealed==B-M);
        CHECK(!z.underruns && !z.overruns && !z.discarded && !z.rejected);
    }
    CHECK(early && late);
    if (saturate) CHECK(positive && negative);
    cl48_async_destroy(s);
}

/* At nominal rate the first two demands are 34 and 35. With no new
   arrivals the second pull needs an initial fill of at least 69. A push
   of 93 after the first pull needs capacity of at least B - 34 + 93. */
static void boundary(unsigned fill, int push) {
    cl48_async_config cfg=cl48_async_defaults(1);
    cfg.max_ppm=0; cfg.target=fill; cfg.capacity=128; cfg.max_pull=M;
    cl48_async *s=cl48_async_create(&cfg);
    CHECK(s);
    float input[93]={0},output[M];
    CHECK(cl48_async_push(s,input,fill)==fill);
    CHECK(cl48_async_pull(s,output,M)==CL48_ASYNC_AUDIO);
    CHECK(cl48_async_status(s).after==fill-34);
    if (push) CHECK(cl48_async_push(s,input,93)==(fill==69 ? 93u : 0u));
    cl48_async_result result=cl48_async_pull(s,output,M);
    cl48_async_stats z=cl48_async_status(s);
    if (fill==69) {
        CHECK(result==CL48_ASYNC_AUDIO && z.before==(push ? 128u : 35u));
        CHECK(z.consumed==69 && z.after==(push ? 93u : 0u));
    } else if (push) {
        CHECK(result==CL48_ASYNC_OVERRUN && z.overruns==1 && z.rejected==93);
    } else {
        CHECK(result==CL48_ASYNC_UNDERRUN && z.underruns==1 && z.before==34);
    }
    cl48_async_destroy(s);
}

int main(void) {
    for (int saturate=0;saturate<=1;saturate++) {
        schedule(-300,saturate);
        schedule(300,saturate);
    }
    boundary(69,0); boundary(68,0);
    boundary(69,1); boundary(70,1);
    puts("PASS ASRC prefix budgets, drift, jitter, cursor wrap and one-frame fault boundaries");
}
