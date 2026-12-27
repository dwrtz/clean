#include <stdint.h>

/*@ count n 1048576;
    span a 1 1;
    span b 1 1;
    span in 2 2;
*/
static inline void cl_stereo(float *restrict a, float *restrict b,
                             const float *restrict in, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        a[i] = in[i * 2u];
        b[i] = in[i * 2u + 1u];
    }
}

/*@ count n 512; stride step 64;
    span out 1 1;
    span src step 1;
*/
static inline void cl_gather(float *restrict out, const float *restrict src,
                             unsigned n, unsigned step) {
    for (unsigned i = 0; i < n; ++i) {
        out[i] = src[i * step];
    }
}

/*@ count n 512; stride step 64;
    span out step 1;
    span src 1 1;
*/
static inline void cl_scatter(float *restrict out, const float *restrict src,
                              unsigned n, unsigned step) {
    for (unsigned i = 0; i < n; ++i) {
        out[i * step] = src[i];
    }
}
