/* Timer-driven integration example. Replace the timers with real device
   callbacks. Capture owns push, playback owns pull and status. The main
   thread prints immutable snapshots, outside both audio paths.
   The two sample clocks share only the POSIX simulation timebase. */
#define _POSIX_C_SOURCE 200809L
#include "cl48_async.h"
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { FRAMES=32, CHANNELS=2, WORDS=FRAMES*CHANNELS };
static const double capture_hz=48000.0*(1+220e-6), playback_hz=44100.0*(1-80e-6);
static const uint64_t second=1000000000;

typedef struct {
    cl48_async_stats stats;
    unsigned capture_misses, playback_misses;
} snapshot;

typedef struct {
    cl48_async *stream;
    uint64_t epoch, stop, first;
    snapshot *reports;
    uint64_t *push_at, *pull_at;
    unsigned input_calls, output_calls, preroll, output_misses;
    double checksum;
    atomic_uint failed, input_misses, published;
} demo;

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*second+t.tv_nsec;
}

/* Calculate each release from its original epoch. No integer-period drift.
   A late thread catches up without skipping scheduled callbacks. */
static uint64_t due(const demo *d, unsigned index, double rate) {
    return d->epoch+(uint64_t)llround((double)index*FRAMES*second/rate);
}
static int wait_until(demo *d, uint64_t ns) {
#ifdef __APPLE__
    /* nanosleep is relative. Recheck the original monotonic deadline
       after each wakeup, including interruptions. */
    for (;;) {
        uint64_t t=now();
        if (t>=ns) break;
        uint64_t left=ns-t;
        struct timespec delay={(time_t)(left/second),(long)(left%second)};
        if (nanosleep(&delay,NULL) && errno!=EINTR) {
            atomic_store(&d->failed,1);
            break;
        }
    }
#else
    struct timespec t={(time_t)(ns/second),(long)(ns%second)};
    int err;
    do err=clock_nanosleep(CLOCK_MONOTONIC,TIMER_ABSTIME,&t,NULL);
    while (err==EINTR);
    if (err) atomic_store(&d->failed,1);
#endif
    return !atomic_load(&d->failed);
}

static void *capture(void *arg) {
    demo *d=arg;
    uint32_t seed=77;
    float io[WORDS];
    for (unsigned k=1;;k++) {
        uint64_t t=due(d,k,capture_hz);
        if (t>d->stop || !wait_until(d,t)) break;
        /* Fresh bounded test noise stands in for a stereo ADC block. */
        for (unsigned i=0;i<WORDS;i++) {
            seed=seed*1664525u+1013904223u;
            io[i]=(float)(seed>>8)*0x1p-25f-0.25f;
        }
        if (d->push_at) d->push_at[k-1]=now()-d->epoch;
        size_t accepted=cl48_async_push(d->stream,io,FRAMES);
        if (accepted==CL48_ERROR) { atomic_store(&d->failed,1); break; }
        /* A full queue rejects the whole packet. Never block or retry it. */
        d->input_calls=k;
        if (now()>due(d,k+1,capture_hz)) atomic_fetch_add(&d->input_misses,1);
    }
    return NULL;
}

static void *playback(void *arg) {
    demo *d=arg;
    float io[WORDS];
    unsigned published=0;
    for (unsigned k=1;;k++) {
        uint64_t t=due(d,k,playback_hz), next=due(d,k+1,playback_hz);
        if (t>d->stop || !wait_until(d,t)) break;
        /* Start empty. Play the returned silence during preroll, then
           always deliver all FRAMES, including any concealed block. */
        if (d->pull_at) d->pull_at[k-1]=now()-d->epoch;
        cl48_async_result result=cl48_async_pull(d->stream,io,FRAMES);
        uint64_t finish=now();
        if (result==CL48_ASYNC_INVALID) { atomic_store(&d->failed,1); break; }
        d->output_calls=k;
        d->output_misses+=finish>next;
        if (!d->first) {
            if (result==CL48_ASYNC_AUDIO) d->first=finish;
            else d->preroll+=FRAMES;
        }
        /* A DAC would consume io here. Observe the result without file I/O. */
        d->checksum+=io[WORDS-1];
        if (next>d->epoch+(published+1)*second) {
            d->reports[published]=(snapshot){cl48_async_status(d->stream),
                atomic_load(&d->input_misses),d->output_misses};
            atomic_store_explicit(&d->published,++published,memory_order_release);
        }
    }
    return NULL;
}

static void print_report(unsigned i, const snapshot *r) {
    const cl48_async_stats *z=&r->stats;
    printf("s=%u pre=%u post=%u filtered=%.2f ppm=%+.2f capture_misses=%u "
           "playback_misses=%u concealed=%"PRIu64" rejected=%"PRIu64
           " underruns=%"PRIu64" overruns=%"PRIu64"\n",i+1,z->before,z->after,
           z->filtered_fill,z->ppm,r->capture_misses,r->playback_misses,
           z->concealed,z->rejected,z->underruns,z->overruns);
    fflush(stdout);
}

/* Store timestamp order once, after both threads have exited. Capture
   wins ties. This is a callback-entry trace, not an atomic queue history. */
static int save_order(const demo *d, const char *path) {
    FILE *f=fopen(path,"w");
    if (!f) return 1;
    fputs("start_ns,endpoint\n",f);
    unsigned i=0,j=0;
    while (i<d->input_calls || j<d->output_calls) {
        if (j>=d->output_calls ||
            (i<d->input_calls && d->push_at[i]<=d->pull_at[j]))
            fprintf(f,"%"PRIu64",capture\n",d->push_at[i++]);
        else fprintf(f,"%"PRIu64",playback\n",d->pull_at[j++]);
    }
    int error=ferror(f);
    return fclose(f)!=0 || error;
}
static unsigned parse_number(const char *s,unsigned max) {
    char *end;
    unsigned long n=strtoul(s,&end,10);
    return *end || !n || n>max ? 0 : (unsigned)n;
}

int main(int argc, char **argv) {
    unsigned long seconds=argc>1 ? (!strcmp(argv[1],"--quick")?1:parse_number(argv[1],3600)) : 10;
    cl48_async_config cfg=cl48_async_defaults(CHANNELS);
    if (argc>=4) {
        cfg.target=parse_number(argv[2],1048576);
        cfg.capacity=parse_number(argv[3],1048576);
    }
    if (argc>5 || argc==3 || !seconds || !cfg.target || !cfg.capacity) {
        fputs("usage: dual_clock [seconds | --quick] [target capacity [order.csv]]\n",stderr);
        return 2;
    }
    cfg.max_pull=FRAMES;
    demo d={.stream=cl48_async_create(&cfg),.reports=calloc(seconds,sizeof(snapshot))};
    int status=1;
    if (argc==5) {
        /* At these exact rates there are fewer than 1600 calls/second. */
        size_t slots=seconds*1600;
        d.push_at=calloc(slots,sizeof(uint64_t));
        d.pull_at=calloc(slots,sizeof(uint64_t));
        if (!d.push_at || !d.pull_at) goto cleanup;
        for (size_t i=0;i<slots;i+=128) d.push_at[i]=d.pull_at[i]=UINT64_MAX;
    }
    if (!d.stream || !d.reports) { fputs("initialization failed\n",stderr); goto cleanup; }
    printf("capture_hz=%.3f playback_hz=%.3f expected_ppm=%+.3f frames=%d target=%u "
           "capacity=%u kernel=%s startup=empty\n",capture_hz,playback_hz,
           1e6*((capture_hz/48000.0)/(playback_hz/44100.0)-1),FRAMES,
           cfg.target,cfg.capacity,cl48_async_backend(d.stream));
    fflush(stdout);
    d.epoch=now()+20000000; /* let both threads start before the first release */
    d.stop=d.epoch+seconds*second;
    pthread_t source, sink;
    int err=pthread_create(&source,NULL,capture,&d);
    if (!err) {
        err=pthread_create(&sink,NULL,playback,&d);
        if (err) { atomic_store(&d.failed,1); pthread_join(source,NULL); }
    }
    if (err) { fprintf(stderr,"pthread_create: %s\n",strerror(err)); goto cleanup; }
    unsigned printed=0;
    for (unsigned i=1;i<=seconds && wait_until(&d,d.epoch+i*second);i++) {
        unsigned ready=atomic_load_explicit(&d.published,memory_order_acquire);
        for (;printed<ready;printed++) print_report(printed,&d.reports[printed]);
    }
    pthread_join(source,NULL);
    pthread_join(sink,NULL);
    uint64_t finish=now();
    for (;printed<atomic_load(&d.published);printed++) print_report(printed,&d.reports[printed]);
    cl48_async_stats z=cl48_async_status(d.stream);
    uint64_t queued=(uint64_t)d.input_calls*FRAMES-z.rejected-z.discarded-z.consumed;
    printf("final wall_s=%.4f first_audio_ms=%.3f preroll_frames=%u capture_calls=%u "
           "playback_calls=%u capture_misses=%u playback_misses=%u queued=%"PRIu64
           " rendered=%"PRIu64" concealed=%"PRIu64" rejected=%"PRIu64
           " discarded=%"PRIu64" underruns=%"PRIu64" overruns=%"PRIu64
           " ppm=%+.2f checksum=%.9g\n",(finish-d.epoch)*1e-9,
           d.first?(d.first-d.epoch)*1e-6:-1.0,d.preroll,d.input_calls,d.output_calls,
           atomic_load(&d.input_misses),d.output_misses,queued,z.rendered,z.concealed,
           z.rejected,z.discarded,z.underruns,z.overruns,z.ppm,d.checksum);
    /* Deadline misses are observations, not fatal conditions in this demo. */
    status=atomic_load(&d.failed) || printed!=seconds || !d.first ||
           queued>cfg.capacity || !isfinite(d.checksum) ||
           z.rendered+z.concealed!=(uint64_t)d.output_calls*FRAMES;
    if (!status && argc==5 && save_order(&d,argv[4])) {
        fputs("failed to write timestamp trace\n",stderr);
        status=1;
    }
cleanup:
    free(d.push_at); free(d.pull_at);
    cl48_async_destroy(d.stream);
    free(d.reports);
    return status;
}
