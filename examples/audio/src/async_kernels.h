#ifndef CL48_ASYNC_KERNELS_H
#define CL48_ASYNC_KERNELS_H
/* Include after kernels.h. Each input frame spans 147 ticks of 2^32
   units. A worker may start at a nonzero offset into its snapshot. */
typedef void (*async_fn)(float *restrict, unsigned, const float *restrict,
                         uint64_t, uint64_t, unsigned);

/* Four-point Lagrange interpolant in first and second differences.
   The origin is the second of four consecutive rows. For the first and
   last two phase intervals we shift the stencil, keeping the input window
   unchanged so the final interval extrapolates by less than one tick.
   The differences preserve constant signals and limit cancellation. */
static inline float phase_cubic(float a, float b, float c, float d, float u) {
    float slope=c-b;
    float second_l=slope-(b-a), second_r=(d-c)-slope;
    float bend=(2.0f-u)*second_l+(1.0f+u)*second_r;
    return b+u*(slope+((u-1.0f)*(1.0f/6.0f))*bend);
}

#if CL48_X86
/* Four independent FIRs share every source load. Two accumulators per row
   keep the FMA pipelines busy even when the input window remains in L1. */
#define FOUR_DOTS(attr,isa,vec,lanes,zero,load,weight,fma,add,reduce,sub,mul,set) \
static inline attr float phase_##isa(const float *x, const float *h0, const float *h1, \
                                    const float *h2, const float *h3, unsigned n, float u) { \
    vec a=zero(), b=a, c=a, d=a, aa=a, bb=a, cc=a, dd=a; \
    unsigned k=0; \
    for (;k+2*lanes<=n;k+=2*lanes) { \
        vec v=load(x+k), w=load(x+k+lanes); \
        a=fma(v,weight(h0+k),a); aa=fma(w,weight(h0+k+lanes),aa); \
        b=fma(v,weight(h1+k),b); bb=fma(w,weight(h1+k+lanes),bb); \
        c=fma(v,weight(h2+k),c); cc=fma(w,weight(h2+k+lanes),cc); \
        d=fma(v,weight(h3+k),d); dd=fma(w,weight(h3+k+lanes),dd); \
    } \
    if (k<n) { \
        vec v=load(x+k); \
        a=fma(v,weight(h0+k),a); b=fma(v,weight(h1+k),b); \
        c=fma(v,weight(h2+k),c); d=fma(v,weight(h3+k),d); \
    } \
    a=add(a,aa); b=add(b,bb); c=add(c,cc); d=add(d,dd); \
    vec slope=sub(c,b), ll=sub(slope,sub(b,a)), rr=sub(sub(d,c),slope); \
    vec bend=fma(set(2.0f-u),ll,mul(set(1.0f+u),rr)); \
    vec q=fma(set((u-1.0f)*(1.0f/6.0f)),bend,slope); \
    return reduce(fma(set(u),q,b)); \
}
FOUR_DOTS(A2,avx2,__m256,8,_mm256_setzero_ps,_mm256_loadu_ps,_mm256_load_ps,
          _mm256_fmadd_ps,_mm256_add_ps,sum8,_mm256_sub_ps,_mm256_mul_ps,_mm256_set1_ps)
FOUR_DOTS(A5,avx512,__m512,16,_mm512_setzero_ps,_mm512_loadu_ps,_mm512_load_ps,
          _mm512_fmadd_ps,_mm512_add_ps,_mm512_reduce_add_ps,
          _mm512_sub_ps,_mm512_mul_ps,_mm512_set1_ps)
#undef FOUR_DOTS
#endif

static inline float phase_scalar(const float *x, const float *h0, const float *h1,
                                 const float *h2, const float *h3, unsigned n, float u) {
    return phase_cubic(dot_scalar(x,h0,n),dot_scalar(x,h1,n),
                       dot_scalar(x,h2,n),dot_scalar(x,h3,n),u);
}

#define ASYNC_PROCESS(attr,isa,quality,width) \
static attr void async_##isa##_##quality(float *restrict out, unsigned stride, \
        const float *restrict src, uint64_t r, uint64_t step, unsigned count) { \
    if ((uint32_t)r==0 && step==(UINT64_C(160)<<32)) { \
        isa##_##quality(out,stride,src,(unsigned)(r>>32),count); \
        return; \
    } \
    for (unsigned j=0;j<count;j++,r+=step) { \
        const unsigned tick=(unsigned)(r>>32), p=tick%147; \
        const float *x=src+tick/147; \
        if ((uint32_t)r==0) { \
            out[j*stride]=dot_##isa(x,src_##quality[p],width); \
            continue; \
        } \
        const unsigned k=p==0 ? 0 : p>144 ? 143 : p-1; \
        float u=(float)(p-k)-1.0f+(float)(uint32_t)r*0x1p-32f; \
        out[j*stride]=phase_##isa(x,src_##quality[k],src_##quality[k+1], \
                                 src_##quality[k+2],src_##quality[k+3],width,u); \
    } \
}
#define ASYNC_SET(attr,isa) \
    ASYNC_PROCESS(attr,isa,fast,SRC_FAST_TAPS) \
    ASYNC_PROCESS(attr,isa,hifi,SRC_HIFI_TAPS) \
    ASYNC_PROCESS(attr,isa,linear,SRC_LINEAR_TAPS)
ASYNC_SET(,scalar)
#if CL48_X86
ASYNC_SET(A2,avx2)
ASYNC_SET(A5,avx512)
#endif
#undef ASYNC_SET
#undef ASYNC_PROCESS

static inline async_fn select_async(kernel_fn kernel) {
#define MAP(isa) \
    if (kernel==isa##_fast) return async_##isa##_fast; \
    if (kernel==isa##_hifi) return async_##isa##_hifi; \
    if (kernel==isa##_linear) return async_##isa##_linear;
    MAP(scalar)
#if CL48_X86
    MAP(avx2)
    MAP(avx512)
#endif
#undef MAP
    return NULL;
}
#endif
