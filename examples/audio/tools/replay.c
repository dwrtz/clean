/* Replay each logged callback once, in entry order. The estimated latency
   is the target depth alone. Actual playback also depends on packet age,
   filter phase, output queue and host scheduling. */
#include "cl48_async.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N=32, CHANNELS=2 };

static int trial(FILE *f,unsigned target,unsigned capacity) {
    cl48_async_config cfg=cl48_async_defaults(CHANNELS);
    cfg.target=target;
    cfg.capacity=capacity;
    cl48_async *s=cl48_async_create(&cfg);
    if (!s) return 1;
    rewind(f);
    char line[128], end[24];
    uint64_t time_ns=0, last=0, first=0, input=0, output=0, pre=0;
    float io[N*CHANNELS];
    uint32_t seed=77;
    int ok=fgets(line,sizeof(line),f) && !strcmp(line,"start_ns,endpoint\n");
    while (ok && fgets(line,sizeof(line),f)) {
        char extra;
        if (sscanf(line,"%" SCNu64 ",%23[a-z]%c",&time_ns,end,&extra)!=3 ||
            extra!='\n' || time_ns<last || !time_ns) { ok=0; break; }
        last=time_ns;
        if (!strcmp(end,"capture")) {
            for (unsigned j=0;j<N*CHANNELS;j++) {
                seed=seed*1664525u+1013904223u;
                io[j]=(float)(seed>>8)*0x1p-25f-.25f;
            }
            if (cl48_async_push(s,io,N)==CL48_ERROR) ok=0;
            input+=N;
        } else if (!strcmp(end,"playback")) {
            cl48_async_result result=cl48_async_pull(s,io,N);
            if (result==CL48_ASYNC_INVALID) ok=0;
            if (!first) {
                if (result==CL48_ASYNC_AUDIO) first=time_ns;
                else pre+=N;
            }
            output+=N;
        } else ok=0;
    }
    cl48_async_stats z=cl48_async_status(s);
    ok=ok && !ferror(f) && input && output && z.rendered+z.concealed==output &&
       z.rejected+z.consumed+z.discarded<=input &&
       input-z.rejected-z.consumed-z.discarded<=capacity;
    if (ok)
        printf("%u,%u,%.4f,%.4f,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64
               ",%"PRIu64",%zu\n",target,capacity,target/48.0,first?first*1e-6:-1.0,
               pre,z.underruns,z.overruns,z.concealed-pre,z.discarded,z.rejected,
               cl48_async_bytes(s));
    cl48_async_destroy(s);
    return !ok;
}

int main(int argc,char **argv) {
    if (argc!=2) { fputs("usage: replay order.csv\n",stderr); return 2; }
    FILE *f=fopen(argv[1],"r");
    if (!f) { perror(argv[1]); return 1; }
    puts("target,capacity,target_ms,first_audio_ms,startup,underruns,overruns,"
         "post_start_concealed,discarded,rejected,bytes");
    int error=trial(f,96,256) || trial(f,256,512) || trial(f,256,1024);
    for (unsigned target=64;target<=1024 && !error;target+=32)
        error=trial(f,target,2048);
    fclose(f);
    if (error) fputs("invalid timestamp trace or stream accounting error\n",stderr);
    return error;
}
