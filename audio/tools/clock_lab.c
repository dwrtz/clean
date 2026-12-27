/* Deterministic discrete-event test of the public production API. No wall
   clock or sleep. Capture and playback advance on independent oscillators. */
#include "cl48_async.h"
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REQUIRE(e) do { if (!(e)) {fprintf(stderr,"%s line %d failed %s\n",name,__LINE__,#e);exit(1);} } while(0)
#define U (UINT64_C(147)<<32)
typedef struct {
    const char *name;
    double seconds,source,sink,jitter;
    unsigned packet,block,target,capacity;
    double limit;
} scenario;
static const scenario suite[]={
    {"nominal", 24,  0,   0,   0,16,32,96,256,1000},
    {"faster",  30,220, -80,   0,16,32,96,256,1000},
    {"slower",  30,-200,100,   0,16,32,96,256,1000},
    {"reversal",48,270,  20, 100,16,32,96,256,1000},
    {"jitter",  30,130, -50, 650,16,32,96,256,1000},
    {"outage",  24,130, -50, 200,16,32,96,256,1000},
    {"saturation",20,2000,0,  0,16,32,96,512,1000},
    {"low_latency",30,50,-30, 35, 8, 8,24, 64,1000},
    {"open_loop",30,220,-80,   0,16,32,96,256,0}
};
static double source(const scenario *test,double t) {
    return !strcmp(test->name,"reversal") && t>=20.0 ? -230 : test->source;
}
static double jitter(double max_us, uint32_t *seed) {
    *seed=*seed*1664525u+1013904223u;
    return (*seed>>8)*0x1p-24*max_us;
}

static void simulate(const scenario *test, FILE *trace, FILE *summary) {
    const char *name=test->name;
    cl48_async_config cfg=cl48_async_defaults(2);
    cfg.capacity=test->capacity; cfg.target=test->target;
    cfg.max_pull=test->block; cfg.max_ppm=test->limit;
    const unsigned m=test->block, p=test->packet;
    cl48_async *s=cl48_async_create(&cfg);
    REQUIRE(s && p<=16 && m<=32);
    double fout=44100*(1+test->sink*1e-6), dt=m/fout;
    double start=0, freq=48000*(1+test->source*1e-6);
    uint32_t seed=10;
    double j=jitter(test->jitter,&seed), observed_jitter=0;
    double ready=p/freq+j*1e-6, emit=.020;
    float io[64];
    /* Record physical capture times independently of the converter.
       An accepted packet's first sample is captured one packet duration
       before packet completion. Queue includes only accepted packets. */
    double capture[512];
    uint64_t accepted=0,submitted=0,late=0,steady=0;
    unsigned low=cfg.capacity, high=0, window_lo=cfg.capacity, window_hi=0;
    double sum=0, sum2=0, fill=0, age=0, first=-1, worst=0;
    double gap_start=-1, gap_recovery=-1, peak_ppm=0;
    cl48_async_stats z=cl48_async_status(s);
    unsigned pulls=(unsigned)ceil(test->seconds/dt);
    for (unsigned call=0;call<pulls;call++) {
        double t=call*dt;
        double actual=(source(test,t)-test->sink)/(1+test->sink*1e-6);
        while (ready<=t) {
            int drop=!strcmp(name,"outage") && start>=6.0 && start<6.050;
            if (!drop) {
                for (unsigned k=0;k<p;k++) {
                    double theta=6283.185307179586*(start+k/freq);
                    io[2*k]=(float)cos(theta); io[2*k+1]=(float)sin(theta);
                }
                size_t ok=cl48_async_push(s,io,p);
                REQUIRE(ok==0 || ok==p);
                for (size_t k=0;k<ok;k++)
                    capture[(accepted+k)%cfg.capacity]=start+k/freq;
                accepted+=ok; submitted+=p;
                observed_jitter=(ready-start-p/freq)*1e6;
            }
            start+=p/freq; freq=48000*(1+source(test,start)*1e-6);
            j=jitter(test->jitter,&seed);
            /* An early packet behind a delayed packet is delivered in
               the same burst. Preserve timestamp order at the FIFO. */
            ready=fmax(ready,start+p/freq+j*1e-6);
        }
        cl48_async_stats prev=z;
        cl48_async_result status=cl48_async_pull(s,io,m);
        z=cl48_async_status(s);
        REQUIRE(status>=0 && z.before<=cfg.capacity && z.after<=z.before);
        REQUIRE(z.phase<U && fabs(z.ppm)<=test->limit+1e-9);
        REQUIRE(accepted==z.consumed+z.discarded+z.after);
        REQUIRE(submitted==accepted+z.rejected);
        REQUIRE(z.rendered+z.concealed==(uint64_t)(call+1)*m);
        for (unsigned k=0;k<2*m;k++) REQUIRE(isfinite(io[k]));
        if (status==CL48_ASYNC_AUDIO) {
            REQUIRE(fabs(z.ppm-prev.ppm)<=cfg.slew_ppm_s*m/44100.0+1e-8);
            REQUIRE(prev.phase+m*z.step==(z.consumed-prev.consumed)*U+z.phase);
            if (first<0) first=t;
            if (gap_start>=0 && gap_recovery<0) gap_recovery=t-gap_start;
            peak_ppm=fmax(peak_ppm,fabs(z.ppm));
            if (z.before<low) low=z.before;
            if (z.before>high) high=z.before;
            if (t>=test->seconds-8) {
                double then=capture[(prev.consumed+prev.discarded)%cfg.capacity]+
                            ((double)prev.phase/U)/freq;
                REQUIRE(t>=then);
                age+=t-then;
                fill+=z.before-(double)prev.phase/U;
                sum+=z.ppm;
                sum2+=z.ppm*z.ppm;
                steady++;
                if (test->limit>0 && strcmp(name,"saturation")) {
                    /* Phase difference to a physical 1 kHz source.
                       Compare with interpolated physical capture time. */
                    double err=remainder(atan2(io[1],io[0])-6283.185307179586*then,
                                         6.283185307179586);
                    worst=fmax(worst,fabs(err/6283.185307179586+71.915e-6));
                }
            }
        } else if (first>=0) {
            if (gap_start<0) gap_start=t;
            late+=m;
        }
        if (z.before<window_lo) window_lo=z.before;
        if (z.before>window_hi) window_hi=z.before;
        if (t+dt>=emit || call==pulls-1) {
            fprintf(trace,"%s,%.7f,%u,%u,%u,%u,%u,%.6f,%.6f,%.6f,%" PRIu64
                    ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%s,%.3f\n",name,t,z.before,
                    window_lo,window_hi,cfg.target,cfg.capacity,z.filtered_fill,actual,z.ppm,
                    z.underruns,z.overruns,z.concealed,z.discarded+z.rejected,
                    z.playing?"playing":"priming",observed_jitter);
            emit+=.020; window_lo=cfg.capacity; window_hi=0;
        }
    }
    REQUIRE(steady>0 && first>=0);
    double mean=sum/steady, deviation=sqrt(fmax(0,sum2/steady-mean*mean));
    double drift=(source(test,test->seconds)-test->sink)/(1+test->sink*1e-6);
    fprintf(summary,"%s,%.0f,%.0f,%.0f,%u,%u,%u,%u,%.0f,%.4f,%.4f,%.4f,%.4f,"
            "%.3f,%.3f,%.3f,%u,%u,%.4f,%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
            ",%" PRIu64 ",%.3f,%.4f\n",name,test->seconds,test->source,test->sink,p,m,
            cfg.target,cfg.capacity,test->jitter,drift,mean,deviation,peak_ppm,
            first*1e3,age/steady*1e3,fill/steady,low,high,test->limit,z.underruns,z.overruns,
            late,z.discarded,z.rejected,gap_recovery<0 ? -1.0 : gap_recovery*1e3,worst*1e6);
    fflush(summary);
    if (!strcmp(name,"saturation") || !strcmp(name,"open_loop")) {
        REQUIRE(z.overruns && z.rejected>0 && peak_ppm==test->limit);
    } else {
        if (!strcmp(name,"outage")) REQUIRE(z.underruns==1 && !z.overruns &&
                                             gap_recovery>0 && gap_recovery<.060);
        else REQUIRE(!z.underruns && !z.overruns && !late);
        REQUIRE(fabs(mean-drift)<5 && fabs(fill/steady-cfg.target)<1);
        REQUIRE(worst<2e-6);
    }
    cl48_async_destroy(s);
}

int main(int argc,char **argv) {
    if (argc!=3) { fputs("usage: clock_lab trace.csv summary.csv\n",stderr); return 2; }
    FILE *trace=fopen(argv[1],"w"), *summary=fopen(argv[2],"w");
    if (!trace || !summary) { perror("clock_lab"); return 1; }
    fputs("case,time_s,fill,min_fill,max_fill,target,capacity,filtered_fill,true_ppm,command_ppm,"
          "underruns,overruns,concealed,discarded,state,jitter_us\n",trace);
    fputs("case,duration_s,source_initial_ppm,sink_ppm,packet,block,target,capacity,jitter_max_us,"
          "true_final_ppm,mean_ppm,std_ppm,peak_abs_ppm,start_ms,mean_age_ms,mean_fill,min_fill,"
          "max_fill,limit_ppm,underruns,overruns,post_start_concealed,discarded,rejected,"
          "first_recovery_ms,max_phase_time_error_us\n",summary);
    for (unsigned i=0;i<sizeof(suite)/sizeof(*suite);i++) simulate(&suite[i],trace,summary);
    if (fclose(trace) || fclose(summary)) return 1;
    puts("PASS dual-clock traces, drift limits, delay, outages and feedback control");
    return 0;
}
