/* Test-only bridge to the same kernel selectors used by the stream.
   Each call receives a contiguous source with its T-1 history included. */
#include "cl48.h"
#include <stdatomic.h>
#include <string.h>
#include "kernels.h"
#include "async_kernels.h"

const char *interp(unsigned quality, unsigned flags, float *dst, unsigned stride,
                   const float *src, uint64_t r, uint64_t step, unsigned count) {
    const char *name=NULL;
    pair_fn pair;
    kernel_fn fixed=select_kernel(flags,(cl48_quality)quality,&name,&pair);
    async_fn evaluate=select_async(fixed);
    if (!evaluate) return NULL;
    evaluate(dst,stride,src,r,step,count);
    return name;
}

int exact_ticks(unsigned quality, unsigned flags) {
    const char *name=NULL;
    pair_fn pair;
    kernel_fn fixed=select_kernel(flags,(cl48_quality)quality,&name,&pair);
    async_fn evaluate=select_async(fixed);
    if (!evaluate) return 0;
    float source[1024], a[147], b[147];
    uint32_t state=149;
    for (unsigned i=0;i<1024;i++) {
        state=state*1664525u+1013904223u;
        source[i]=(state>>8)*0x1p-23f-1;
    }
    for (unsigned start=0;start<160;start++) {
        fixed(a,1,source,start,147);
        evaluate(b,1,source,(uint64_t)start<<32,UINT64_C(160)<<32,147);
        if (memcmp(a,b,sizeof(a))) return -1;
        /* Also hit each integral phase within an otherwise fractional run. */
        for (unsigned j=0;j<147;j++) {
            float y[2];
            uint64_t x=(uint64_t)(start+160*j)<<32;
            evaluate(y,1,source,x,(UINT64_C(160)<<32)+1,2);
            if (memcmp(a+j,y,sizeof(float))) return -1;
        }
    }
    return 1;
}
