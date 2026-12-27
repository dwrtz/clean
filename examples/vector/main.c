/* The verified header is included by clean build. */
#include <stdio.h>

static float x[65537], y[65537];
static uint32_t samples[4096*64], result[4097];

static int axpy(unsigned n) {
    for (unsigned i=0;i<=65536;++i) {
        x[i]=(float)i;
        y[i]=1.0f;
    }
    cl_axpy(x,y,-0.5f,n);
    for (unsigned i=0;i<=65536;++i)
        if (x[i]!=(float)i || y[i]!=(i<n ? 1.0f-0.5f*(float)i : 1.0f)) return 1;
    return 0;
}

static int mix(unsigned n,unsigned step) {
    for (unsigned i=0;i<n;++i) samples[i*step]=i;
    for (unsigned i=0;i<=4096;++i) result[i]=5;
    cl_mix(samples,result,4,3,n,step);
    for (unsigned i=0;i<=4096;++i)
        if (result[i]!=(i<n ? (i-4u)*3u+5u : 5u)) return 1;
    return 0;
}

int main(void) {
    if (axpy(0) || axpy(1) || axpy(37) || axpy(65536)) return 1;
    if (mix(0,1) || mix(1,64) || mix(37,3) || mix(4096,64)) return 1;
    /* (1+2^-23)(1-2^-23) rounds to one. A fused operation would
       leave a nonzero residue after adding -1. */
    volatile float epsilon=1.0f/8388608.0f;
    x[0]=1.0f-epsilon;
    y[0]=-1.0f;
    cl_axpy(x,y,1.0f+epsilon,1);
    if (y[0]!=0.0f) return 1;
    puts("In-place AXPY and strided unsigned mix passed");
    return 0;
}
