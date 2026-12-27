/* Check the exact frame budgets of one serialized callback trace. Changing
   the target or callback order changes the PI steps and requires a new run. */
#include "cl48_async.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N=32, CHANNELS=2 };
static const uint64_t unit=UINT64_C(147)<<32;

static unsigned frames(const char *text) {
    char *end;
    unsigned long n=strtoul(text,&end,10);
    return *text>='0' && *text<='9' && !*end && n<=1048576 ? (unsigned)n : 0;
}

static int replay(FILE *file,cl48_async *s,unsigned target,unsigned capacity) {
    char line[128];
    if (!fgets(line,sizeof line,file) || strcmp(line,"start_ns,endpoint\n")) {
        fputs("invalid trace header\n",stderr);
        return 2;
    }
    /* B is observed just before the first playing pull. Only subsequent
       captures contribute to A. D includes that first pull's demand. */
    unsigned initial=0, fill=0, low=0, high=0;
    uint64_t event=0, last=0, arrived=0, demand=0, phase=0, deficit=0, surplus=0;
    float io[N*CHANNELS]={0}; /* PI control is independent of sample values. */
    while (fgets(line,sizeof line,file)) {
        ++event;
        char *end;
        errno=0;
        uint64_t ns=strtoull(line,&end,10);
        if (*line<'0' || *line>'9' || errno || !ns || ns<last || *end!=',') goto invalid;
        last=ns;
        if (!strcmp(end+1,"capture\n")) {
            size_t n=cl48_async_push(s,io,N);
            if (!n) {
                fprintf(stderr,"overflow event=%"PRIu64" start_ns=%"PRIu64
                        " fill=%u packet=%d capacity=%u\n",event,ns,fill,N,capacity);
                return 1;
            }
            if (n!=N || fill+N>capacity) goto mismatch;
            fill+=N;
            if (initial) {
                if (arrived>UINT64_MAX-N) goto mismatch;
                arrived+=N;
                if (arrived>demand && arrived-demand>surplus) surplus=arrived-demand;
                if (fill>high) high=fill;
            }
        } else if (!strcmp(end+1,"playback\n")) {
            cl48_async_result result=cl48_async_pull(s,io,N);
            cl48_async_stats z=cl48_async_status(s);
            if (result==CL48_ASYNC_UNDERRUN) {
                fprintf(stderr,"underrun event=%"PRIu64" start_ns=%"PRIu64
                        " fill=%u request=%d\n",event,ns,fill,N);
                return 1;
            }
            if (z.before!=fill || z.rejected || z.discarded || z.overruns || z.underruns)
                goto mismatch;
            if (!initial && fill<target) {
                if (result!=CL48_ASYNC_PRIMING || z.after!=fill || z.phase || z.consumed)
                    goto mismatch;
                continue;
            }
            if (result!=CL48_ASYNC_AUDIO || z.step<unit || z.step>(UINT64_C(162)<<32))
                goto mismatch;
            if (!initial) initial=low=high=fill;
            uint64_t ticks=phase+N*z.step, need=ticks/unit;
            if (need>fill || demand>UINT64_MAX-need) goto mismatch;
            demand+=need;
            phase=ticks%unit;
            fill-=(unsigned)need;
            if (z.after!=fill || z.consumed!=demand || z.phase!=phase) goto mismatch;
            if (demand>arrived && demand-arrived>deficit) deficit=demand-arrived;
            if (fill<low) low=fill;
        } else goto invalid;
    }
    if (ferror(file) || !initial) {
        fprintf(stderr,"incomplete trace after %"PRIu64" events\n",event);
        return 2;
    }
    if (deficit!=initial-low || surplus!=high-initial) goto mismatch;
    printf("events=%"PRIu64" target=%u capacity=%u initial=%u deficit=%"PRIu64
           " surplus=%"PRIu64" min_fill=%u max_fill=%u pull_margin=%u push_margin=%u\n",
           event,target,capacity,initial,deficit,surplus,low,high,low,capacity-high);
    return 0;
invalid:
    fprintf(stderr,"invalid trace at event=%"PRIu64"\n",event);
    return 2;
mismatch:
    fprintf(stderr,"stream accounting mismatch at event=%"PRIu64"\n",event);
    return 2;
}

int main(int argc,char **argv) {
    cl48_async_config cfg=cl48_async_defaults(CHANNELS);
    if (argc!=4 || !(cfg.target=frames(argv[2])) || !(cfg.capacity=frames(argv[3]))) {
        fputs("usage: budget order.csv target capacity\n",stderr);
        return 2;
    }
    FILE *file=fopen(argv[1],"r");
    if (!file) { perror(argv[1]); return 2; }
    cl48_async *s=cl48_async_create(&cfg);
    if (!s) { fclose(file); fputs("invalid configuration or initialization failure\n",stderr); return 2; }
    int status=replay(file,s,cfg.target,cfg.capacity);
    cl48_async_destroy(s);
    return fclose(file) ? 2 : status;
}
