#include <stdint.h>

/*@ count n 1024; span data 2 2; */
static inline void cl_compact(uint32_t *restrict data, unsigned n) {
    for (unsigned j = 0; j < n; ++j) {
        data[j] = data[j * 2u + 1u];
    }
}

/*@ count n 4096; span dst 1 1; */
static inline void cl_clear(unsigned char *restrict dst, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        dst[i] = 0;
    }
}
