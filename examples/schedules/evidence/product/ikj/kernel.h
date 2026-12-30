#include <stddef.h>
#include <stdint.h>

static inline void product(size_t rows, size_t cols, size_t inner,
        const uint8_t *a, const uint8_t *b, uint64_t *out) {
    for (size_t h = 0; h < rows*cols; ++h) out[h] = 0;
    for (size_t i = 0; i < rows; ++i) {
        for (size_t k = 0; k < inner; ++k) {
            for (size_t j = 0; j < cols; ++j) {
                out[i*cols+j] += (uint64_t)a[i*inner+k] * b[k*cols+j];
            }
        }
    }
}
