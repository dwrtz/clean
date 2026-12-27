#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* The timed region is the in-place process call. The throughput interval
   additionally includes a fresh input copy, clock reads and a checksum. */
static uint64_t now(clockid_t id) {
    struct timespec t;
    if (clock_gettime(id,&t)) { perror("clock_gettime"); exit(1); }
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static void until(uint64_t ns) {
    struct timespec t={(time_t)(ns/1000000000),(long)(ns%1000000000)};
    int err;
    do err=clock_nanosleep(CLOCK_MONOTONIC,TIMER_ABSTIME,&t,NULL);
    while (err==EINTR);
    if (err) { fprintf(stderr,"sleep failed (%d)\n",err); exit(1); }
}
static int cmp(const void *x, const void *y) {
    uint64_t a=*(const uint64_t *)x, b=*(const uint64_t *)y;
    return (a>b)-(a<b);
}
static const char *names[]={"fast","hifi","linear"};
static void measure(unsigned q, unsigned ch, unsigned block, unsigned threads, unsigned flags,
                    int planar, unsigned calls, int paced) {
    cl48 *s=cl48_create(ch,threads,(cl48_quality)q,flags);
    if (!s) {
        if (flags&(CL48_AVX2|CL48_AVX512)) return;
        fputs("could not create stream\n",stderr); exit(1);
    }
    size_t words=ch*block;
    float *in=malloc(words*sizeof(float)), *io=malloc(words*sizeof(float));
    uint64_t *times=calloc(calls,sizeof(*times)), *done=calloc(calls,sizeof(*done));
    if (!in || !io || !times || !done) abort();
    unsigned seed=13;
    for (size_t i=0;i<words;i++) {
        seed=seed*1664525u+1013904223u;
        in[i]=(float)(seed>>8)*0x1p-24f-0.5f;
    }
    float *p[CL48_MAX_CHANNELS];
    for (unsigned c=0;c<ch;c++) p[c]=io+c*block;
    double sum=0;
    uint64_t outputs=0, work=0;
    unsigned misses=0, late=0;
    for (unsigned i=0;i<256;i++) {
        memcpy(io,in,words*sizeof(float));
        if (planar) cl48_planar(s,p,block);
        else cl48_interleaved(s,io,block);
    }
    cl48_reset(s);
    uint64_t cpu=now(CLOCK_PROCESS_CPUTIME_ID);
    uint64_t begin=now(CLOCK_MONOTONIC);
    for (unsigned i=0;i<calls;i++) {
        uint64_t release=begin+(uint64_t)i*block*1000000000/48000;
        if (paced==1 && i) until(release);
        if (paced==2 && i) while (now(CLOCK_MONOTONIC)<release) {}
        memcpy(io,in,words*sizeof(float));
        uint64_t t=now(CLOCK_MONOTONIC);
        size_t m=planar ? cl48_planar(s,p,block) : cl48_interleaved(s,io,block);
        uint64_t end=now(CLOCK_MONOTONIC);
        if (m>block) abort();
        times[i]=end-t;
        done[i]=paced ? end-release : times[i];
        work+=times[i];
        misses+=times[i]*48000>(uint64_t)block*1000000000;
        late+=done[i]*48000>(uint64_t)block*1000000000;
        outputs+=m;
        if (m) sum+=io[m-1];
    }
    uint64_t elapsed=now(CLOCK_MONOTONIC)-begin;
    cpu=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    if (outputs!=((uint64_t)block*calls*147+159)/160) abort();
    cl48_stats z=cl48_counters(s);
    qsort(times,calls,sizeof(*times),cmp);
    qsort(done,calls,sizeof(*done),cmp);
    printf("%s,%s,%s,%s,%u,%u,%u,%s,%zu,%u,%u,%.1f,%.1f,%" PRIu64 ",%" PRIu64 ",%" PRIu64
           ",%" PRIu64 ",%u,%" PRIu64 ",%" PRIu64 ",%u,%.3f,%.3f,%.3f,%" PRIu64 ",%" PRIu64
           ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%.10g\n",
           paced==2?"dedicated":paced?"paced":"burst",names[q],cl48_backend(s),planar?"planar":"interleaved",
           ch,block,threads,threads==1?"single":(flags&CL48_SPIN)?"spin":"sleep",
           cl48_bytes(s),cl48_taps(s),calls,block*1e9/48000,(double)work/calls,
           times[calls/2],times[(calls*99-1)/100],times[(calls*999-1)/1000],times[calls-1],
           misses,done[(calls*99-1)/100],done[calls-1],late,
           (double)block*calls*1e9/(48000*elapsed),outputs*ch*1e3/elapsed,(double)cpu/elapsed,
           z.dispatched,z.completed,z.recomputed,z.busy,z.offered_samples,z.used_samples,sum);
    fflush(stdout);
    cl48_destroy(s);
    free(times); free(done); free(io); free(in);
}

int main(int argc, char **argv) {
    int paced=argc==2 && !strcmp(argv[1],"--paced");
    if (argc==2 && !strcmp(argv[1],"--dedicated")) paced=2;
    int brief=argc==2 && !strcmp(argv[1],"--quick");
    if (argc>1 && !brief && !paced) { fputs("usage: bench [--quick|--paced|--dedicated]\n",stderr); return 2; }
    puts("mode,quality,kernel,layout,channels,frames,threads,policy,bytes,taps,calls,budget_ns,mean_ns,"
         "p50_ns,p99_ns,p999_ns,max_ns,compute_overruns,release_to_done_p99_ns,release_to_done_max_ns,"
         "deadline_misses,wall_x_realtime,wall_Msamples_s,process_cpu_per_wall,dispatched,used,recomputed,busy,offered_samples,used_samples,checksum");
    if (paced) {
        for (unsigned n=8;n<=128;n*=2)
            measure(CL48_HIFI,2,n,1,0,0,3000,paced);
        measure(CL48_HIFI,2,128,2,CL48_SPIN,0,1200,paced);
        measure(CL48_HIFI,16,128,4,CL48_SPIN,1,1200,paced);
        return 0;
    }
    if (!brief) {
        const unsigned blocks[]={1,8,16,32,64,128,256,512};
        for (unsigned q=0;q<3;q++) {
            for (unsigned i=0;i<sizeof(blocks)/sizeof(*blocks);i++)
                measure(q,2,blocks[i],1,0,0,30000,0);
            measure(q,2,64,1,CL48_SCALAR,0,10000,0);
            cl48 *probe=cl48_create(2,1,(cl48_quality)q,0);
            if (!probe) abort();
            if (strcmp(cl48_backend(probe),"avx2"))
                measure(q,2,64,1,CL48_AVX2,0,30000,0);
            if (strcmp(cl48_backend(probe),"avx512f"))
                measure(q,2,64,1,CL48_AVX512,0,30000,0);
            cl48_destroy(probe);
            measure(q,1,32,1,0,0,20000,0);
        }
    }
    for (unsigned ch=2;ch<=32;ch*=4) {
        for (unsigned block=64;block<=512;block*=2) {
            unsigned reps=brief?2000:8000;
            for (unsigned layout=0;layout<=(brief?0u:1u);layout++) {
                for (unsigned nt=1;nt<=4;nt*=2)
                    measure(CL48_HIFI,ch,block,nt,nt==1?0:CL48_SPIN,layout,reps,0);
                if (!brief && block==512) measure(CL48_HIFI,ch,block,4,0,layout,reps,0);
            }
        }
    }
    return 0;
}
