/* Independent hot resident sequential read calibration. Report source
   bytes / elapsed ns. This is not a measurement of the DRAM bus. */
#include <arm_neon.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static volatile unsigned char sink;

__attribute__((noinline))
static uint8_t consume(const unsigned char *p,size_t n) {
    uint8x16_t a={0}, b={0}, c={0}, d={0};
    for (size_t i=0;i<n;i+=64) {
        uint8x16x4_t x=vld1q_u8_x4(p+i);
        a=veorq_u8(a,x.val[0]);
        b=veorq_u8(b,x.val[1]);
        c=veorq_u8(c,x.val[2]);
        d=veorq_u8(d,x.val[3]);
    }
    return vmaxvq_u8(veorq_u8(veorq_u8(a,b),veorq_u8(c,d)));
}

int main(void) {
    size_t n=192u<<20;
    unsigned char *p=malloc(n);
    if (!p) return 1;
    for (size_t i=0;i<n;i++) p[i]=(unsigned char)(i*29u+i/331u);
    puts("round,source_bytes,elapsed_ns,check");
    for (int i=-2;i<12;i++) {
        p[i+2]^=(unsigned char)(i+3);
        uint64_t t=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        sink=consume(p,n);
        uint64_t duration=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)-t;
        if (i>=0) printf("%d,%zu,%"PRIu64",%u\n",i,n,duration,sink);
    }
    free(p);
    return 0;
}
