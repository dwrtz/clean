#ifndef CL48_KERNELS_H
#define CL48_KERNELS_H

/* Coefficients are phase-major, oldest first. No padded reads or
   overfetch, even for the last sample of the last frame. */
#include "coeffs.h"
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#define CL48_X86 1
#include <immintrin.h>
#else
#define CL48_X86 0
#endif

#define VALID_SIZE(n) ((n) >= 16 && (n) <= 256 && (n) % 16 == 0)
_Static_assert(VALID_SIZE(SRC_FAST_TAPS) && VALID_SIZE(SRC_HIFI_TAPS) &&
               VALID_SIZE(SRC_LINEAR_TAPS), "unsupported FIR widths");
#undef VALID_SIZE

typedef void (*kernel_fn)(float *restrict, unsigned, const float *restrict, unsigned, unsigned);

static inline float dot_scalar(const float *x, const float *h, unsigned n) {
    float sum=0.0f;
    for (unsigned k=0;k<n;k++) sum+=x[k]*h[k];
    return sum;
}

#if CL48_X86
#define A2 __attribute__((target("avx2,fma")))
#define A5 __attribute__((target("avx512f,avx2,fma")))
static inline A2 float sum8(__m256 x) {
    __m128 a=_mm_add_ps(_mm256_castps256_ps128(x),_mm256_extractf128_ps(x,1));
    a=_mm_add_ps(a,_mm_movehl_ps(a,a));
    return _mm_cvtss_f32(_mm_add_ss(a,_mm_shuffle_ps(a,a,0x55)));
}
static inline A2 float dot_avx2(const float *x, const float *h, unsigned n) {
    __m256 a=_mm256_setzero_ps(), b=a, c=a, d=a;
    unsigned k=0;
#define STEP(v,j) v=_mm256_fmadd_ps(_mm256_loadu_ps(x+k+(j)),_mm256_load_ps(h+k+(j)),v)
    for (;k+32<=n;k+=32) {
        STEP(a,0); STEP(b,8); STEP(c,16); STEP(d,24);
    }
    if (k<n) { STEP(a,0); STEP(b,8); }
#undef STEP
    return sum8(_mm256_add_ps(_mm256_add_ps(a,b),_mm256_add_ps(c,d)));
}
static inline A5 float dot_avx512(const float *x, const float *h, unsigned n) {
    __m512 a=_mm512_setzero_ps(), b=a, c=a, d=a;
    unsigned k=0;
#define STEP(v,j) v=_mm512_fmadd_ps(_mm512_loadu_ps(x+k+(j)),_mm512_load_ps(h+k+(j)),v)
    for (;k+64<=n;k+=64) {
        STEP(a,0); STEP(b,16); STEP(c,32); STEP(d,48);
    }
    if (k<n) STEP(a,0);
    if (k+16<n) STEP(b,16);
    if (k+32<n) STEP(c,32);
#undef STEP
    return _mm512_reduce_add_ps(_mm512_add_ps(_mm512_add_ps(a,b),_mm512_add_ps(c,d)));
}
static inline void relax_cpu(void) { _mm_pause(); }
#else
static inline void relax_cpu(void) { atomic_signal_fence(memory_order_acq_rel); }
#endif

/* Compute each output directly at its exact rational time. The constant
   divisor is strength-reduced by optimizing compilers. */
#define PROCESS(attr,isa,quality,width) \
static attr void isa##_##quality(float *restrict out, unsigned stride, \
      const float *restrict src, unsigned tick, unsigned count) { \
    for (unsigned j=0;j<count;j++,tick+=160) { \
        const unsigned i=tick/147, p=tick%147; \
        out[j*stride]=dot_##isa(src+i,src_##quality[p],width); \
    } \
} \
static attr void pair_##isa##_##quality(float *restrict left, float *restrict right, unsigned stride, \
      const float *restrict src, unsigned pitch, unsigned tick, unsigned count) { \
    for (unsigned j=0;j<count;j++,tick+=160) { \
        const unsigned i=tick/147, p=tick%147; \
        const float *h=src_##quality[p]; \
        left[j*stride]=dot_##isa(src+i,h,width); \
        right[j*stride]=dot_##isa(src+pitch+i,h,width); \
    } \
}
#define SET(attr,isa) \
    PROCESS(attr,isa,fast,SRC_FAST_TAPS) \
    PROCESS(attr,isa,hifi,SRC_HIFI_TAPS) \
    PROCESS(attr,isa,linear,SRC_LINEAR_TAPS)
SET(,scalar)
#if CL48_X86
SET(A2,avx2)
SET(A5,avx512)
#endif
#undef SET
#undef PROCESS

typedef void (*pair_fn)(float *restrict, float *restrict, unsigned, const float *restrict,
                        unsigned, unsigned, unsigned);
static kernel_fn select_kernel(unsigned flags, cl48_quality q, const char **name, pair_fn *pair) {
    unsigned mode=flags & (CL48_SCALAR|CL48_AVX2|CL48_AVX512);
#define CHOOSE(isa,text) do { *name=text; \
    *pair=q==CL48_FAST ? pair_##isa##_fast : q==CL48_HIFI ? pair_##isa##_hifi : pair_##isa##_linear; \
    return q==CL48_FAST ? isa##_fast : \
                                      q==CL48_HIFI ? isa##_hifi : isa##_linear; } while(0)
#if CL48_X86
    if (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma")) {
        /* This kernel's short horizontal reductions favor 256-bit
           vectors on the measured Zen 4 host. Explicit flags always win. */
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 13
        if (!mode && __builtin_cpu_is("znver4")) CHOOSE(avx2,"avx2");
#endif
        if ((!mode || mode==CL48_AVX512) && __builtin_cpu_supports("avx512f"))
            CHOOSE(avx512,"avx512f");
        if (!mode || mode==CL48_AVX2) CHOOSE(avx2,"avx2");
    }
#endif
    if (!mode || mode==CL48_SCALAR) CHOOSE(scalar,"scalar");
#undef CHOOSE
    return NULL;
}
#endif
