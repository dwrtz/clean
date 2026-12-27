#include <stdint.h>

/*@ count n 96; span dst 1 1; span src 1 1; */
static inline void cl_copy_name(unsigned char *restrict dst, const unsigned char *restrict src, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        dst[i] = src[i];
    }
}
