/* Drive an hour of audio through two different partitions, without keeping
   a recording. Compare every sample after each shared outer boundary. */
#include "cl48.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FRAMES=4093, CHANNELS=2 };
static float a[CHANNELS*FRAMES], b[CHANNELS*FRAMES];

int main(void) {
    cl48 *serial=cl48_create(CHANNELS,1,CL48_HIFI,0);
    cl48 *multi=cl48_create(CHANNELS,2,CL48_HIFI,CL48_SPIN);
    if (!serial || !multi) abort();
    const uint64_t end=48000ull*3600;
    uint64_t read=0, written=0;
    uint32_t seed=29353;
    unsigned pattern[]={1,16,32,63,127,159,160,161,512,513,64,1441};
    unsigned next=0;
    while (read<end) {
        size_t n=end-read<FRAMES ? (size_t)(end-read) : FRAMES;
        for (size_t i=0;i<n*CHANNELS;i++) {
            seed=seed*1664525u+1013904223u;
            a[i]=(float)(seed>>8)*0x1p-24f-0.5f;
        }
        memcpy(b,a,n*CHANNELS*sizeof(float));
        size_t out=cl48_interleaved(serial,a,n), offset=0;
        if (out>n) abort();
        for (size_t i=0;i<n;) {
            size_t len=pattern[next++%(sizeof(pattern)/sizeof(*pattern))];
            if (len>n-i) len=n-i;
            float *p=b+i*CHANNELS;
            size_t expected=cl48_predict(multi,len);
            size_t m=cl48_interleaved(multi,p,len);
            if (m!=expected || m>len || offset+m>out ||
                memcmp(p,a+offset*CHANNELS,m*CHANNELS*sizeof(float))) abort();
            offset+=m;
            i+=len;
        }
        read+=n;
        written+=offset;
        if (out!=offset || written!=(read*147+159)/160) abort();
    }
    if (written!=44100ull*3600 || !cl48_counters(multi).dispatched) abort();
    printf("PASS 3600 s stereo, %" PRIu64 " in, %" PRIu64 " out, all samples equal, "
           "%zu and %zu stream bytes\n",read,written,cl48_bytes(serial),cl48_bytes(multi));
    cl48_destroy(serial); cl48_destroy(multi);
    return 0;
}
