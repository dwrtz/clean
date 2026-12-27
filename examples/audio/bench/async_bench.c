/* Unpaced ASRC throughput. Capture and playback have separate virtual
   clocks and the same packet length. Every playback deadline receives
   one or two entire capture packets at +200 ppm. One thread drives the
   two endpoints serially, helpers, when active, execute the actual FIR.
   Timing excludes device I/O, prefill, warmup and input generation. */
#define _POSIX_C_SOURCE 200809L
#include "cl48_async.h"
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"async_bench:%d: %s\n",__LINE__,#x); exit(1); } } while (0)
enum { BANKS=16, DRIFT=200 };

static uint64_t now(clockid_t clock) {
    struct timespec ts;
    CHECK(!clock_gettime(clock,&ts));
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}
static int compare(const void *a, const void *b) {
    uint64_t x=*(const uint64_t *)a, y=*(const uint64_t *)b;
    return (x>y)-(x<y);
}
static unsigned arrived(unsigned pulls) {
    /* 48 kHz * 1.0002 / 44.1 kHz. No controller or fill data used. */
    return (unsigned)((uint64_t)pulls*160*(1000000+DRIFT)/(147u*1000000u));
}
static unsigned deliver(cl48_async *s, const float *bank, unsigned ch, unsigned block,
                        unsigned first, unsigned stop) {
    for (unsigned j=first;j<stop;j++)
        CHECK(cl48_async_push(s,bank+(j%BANKS)*block*ch,block)==block);
    return stop;
}

static double measure(cl48_quality q, unsigned ch, unsigned block, unsigned nt, int quick) {
    cl48_async_config cfg=cl48_async_defaults(ch);
    cfg.quality=q;
    cfg.max_pull=block;
    cfg.threads=nt;
    cfg.flags=nt==1 ? 0 : CL48_SPIN;
    /* Keep at least 32 frames beyond two full packets. */
    cfg.target=block<=32 ? 96 : 2*block+32;
    cfg.capacity=block<=32 ? 256 : 512;
    cl48_async *s=cl48_async_create(&cfg);
    CHECK(s);
    const unsigned warm=quick ? 128 : (44100+block-1)/block;
    const unsigned calls=quick ? 512 : 8192;
    const size_t words=block*ch;
    float *bank=malloc(BANKS*words*sizeof(float)), *out=malloc(words*sizeof(float));
    uint64_t *total=malloc(calls*sizeof(uint64_t)), *pull=malloc(calls*sizeof(uint64_t));
    CHECK(bank && out && total && pull);
    uint32_t seed=1997;
    for (size_t i=0;i<BANKS*words;i++) {
        seed=seed*1664525u+1013904223u;
        bank[i]=(float)(seed>>8)*0x1p-24f-0.5f;
    }
    /* Account for about half a packet of quantization at the first pull.
       The slight excess ensures fractional commands even in a short run. */
    unsigned prefill=cfg.target-(3*block+2)/5+5;
    CHECK(prefill<=BANKS*block && cl48_async_push(s,bank,prefill)==prefill);
    unsigned packets=0;
    for (unsigned i=1;i<=warm;i++) {
        packets=deliver(s,bank,ch,block,packets,arrived(i));
        CHECK(cl48_async_pull(s,out,block)==CL48_ASYNC_AUDIO);
    }
    cl48_async_stats start=cl48_async_status(s);
    unsigned fractional=0, least=cfg.capacity, most=0, overruns=0;
    double checksum=0, ppm_sum=0;
    uint64_t cpu=now(CLOCK_PROCESS_CPUTIME_ID);
    uint64_t begin=now(CLOCK_MONOTONIC);
    for (unsigned i=1;i<=calls;i++) {
        unsigned stop=arrived(warm+i);
        uint64_t a=now(CLOCK_MONOTONIC);
        packets=deliver(s,bank,ch,block,packets,stop);
        uint64_t b=now(CLOCK_MONOTONIC);
        cl48_async_result result=cl48_async_pull(s,out,block);
        uint64_t end=now(CLOCK_MONOTONIC);
        CHECK(result==CL48_ASYNC_AUDIO);
        total[i-1]=end-a;
        pull[i-1]=end-b;
        overruns+=(end-a)*44100>(uint64_t)block*1000000000;
        cl48_async_stats z=cl48_async_status(s);
        if (z.before<least) least=z.before;
        if (z.before>most) most=z.before;
        fractional+=(uint32_t)z.step!=0;
        ppm_sum+=z.ppm;
        checksum+=out[words-ch+i%ch];
    }
    uint64_t elapsed=now(CLOCK_MONOTONIC)-begin;
    cpu=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    cl48_async_stats z=cl48_async_status(s);
    CHECK(isfinite(checksum) && fractional>=calls*99/100);
    CHECK(!z.concealed && !z.discarded && !z.rejected && !z.underruns && !z.overruns);
    CHECK(z.rendered-start.rendered==(uint64_t)calls*block);
    CHECK(z.consumed+z.after==prefill+(uint64_t)packets*block);
    cl48_stats old=start.helpers, h=z.helpers;
    CHECK(h.completed+h.recomputed==h.dispatched && h.used_samples<=h.offered_samples);
    qsort(total,calls,sizeof(*total),compare);
    qsort(pull,calls,sizeof(*pull),compare);
    unsigned med=(calls-1)/2, high=(calls*99-1)/100;
    printf("%s,%s,%u,%u,%u,%s,%zu,%u,%u,%u,%u,%u,%u,%u,%.5f,%u,%u,"
           "%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%u,"
           "%.3f,%.3f,%.3f,%.1f,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64","
           "%"PRIu64",%"PRIu64",%.12g\n",
           q==CL48_FAST?"fast":"hifi",cl48_async_backend(s),ch,block,nt,nt==1?"single":"spin",
           cl48_async_bytes(s),cfg.capacity,cfg.target,DRIFT,warm,calls,packets-arrived(warm),
           fractional,ppm_sum/calls,least,most,total[med],total[high],total[calls-1],
           pull[med],pull[high],pull[calls-1],overruns,
           (double)block*calls*1e9/(44100*elapsed),(double)words*calls*1e3/elapsed,
           (double)cpu/elapsed,(double)cpu/calls,h.dispatched-old.dispatched,h.completed-old.completed,
           h.recomputed-old.recomputed,h.busy-old.busy,h.offered_samples-old.offered_samples,
           h.used_samples-old.used_samples,z.underruns+z.overruns,checksum);
    fflush(stdout);
    free(bank); free(out); free(total); free(pull);
    cl48_async_destroy(s);
    return checksum;
}

static void sweep(cl48_quality q, unsigned ch, unsigned block, int quick) {
    double reference=measure(q,ch,block,1,quick);
    for (unsigned nt=2;nt<=4;nt*=2)
        CHECK(reference==measure(q,ch,block,nt,quick));
}

int main(int argc, char **argv) {
    int quick=argc==2 && !strcmp(argv[1],"--quick");
    if (argc>1 && !quick) { fputs("usage: async_bench [--quick]\n",stderr); return 2; }
    puts("quality,kernel,channels,frames,threads,policy,bytes,capacity,target,capture_ppm,"
         "warm_calls,calls,push_packets,fractional_calls,mean_ppm,min_before,max_before,"
         "p50_ns,p99_ns,max_ns,pull_p50_ns,pull_p99_ns,pull_max_ns,compute_overruns,"
         "wall_x_realtime,wall_Msamples_s,process_cpu_per_wall,process_cpu_ns_per_call,"
         "dispatched,used,recomputed,busy,offered_samples,used_samples,xruns,checksum");
    for (unsigned n=8;n<=128;n*=2) sweep(CL48_HIFI,2,n,quick);
    sweep(CL48_FAST,2,32,quick);
    for (unsigned ch=8;ch<=32;ch*=4)
        for (unsigned n=32;n<=128;n*=4) sweep(CL48_HIFI,ch,n,quick);
    return 0;
}
