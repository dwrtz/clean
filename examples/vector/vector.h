#include <stdint.h>

/*@ vector; count n 65536; span x 1 1; span y 1 1; scalar alpha; */
static inline void cl_axpy(const float *restrict x, float *restrict y, float alpha, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        y[i] += alpha * x[i];
    }
}

/*@ vector; count n 4096; stride step 64;
    span x step 1;
    span y 1 1;
    scalar bias;
    scalar gain;
*/
static inline void cl_mix(const uint32_t *restrict x, uint32_t *restrict y,
                          uint32_t bias, uint32_t gain, unsigned n, unsigned step) {
    for (unsigned i = 0; i < n; ++i) {
        y[i] = (x[i * step] - bias) * gain + y[i];
    }
}
