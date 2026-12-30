#include <stddef.h>
#include <stdint.h>
#include <math.h>
#ifdef __FAST_MATH__
#error strict floating point required
#endif
typedef struct {
    size_t rows, cols, depth;
    const float *image, *lhs, *rhs, *values;
    const size_t *offset, *index;
} CleanView;
static inline void compute(const CleanView *v, float *restrict out) {
    #pragma clang fp contract(off) reassociate(off)
    const size_t R = v->rows, N = v->cols, K = v->depth;
    (void)R; (void)K;
    if (!R || !N) return;
    if (N < 32) {
        for (size_t r = 0; r < R; ++r) {
            float buf[1][512];
            for (size_t x = 0; x < N; ++x) {
                 {
                    float acc = 0;
                    for (size_t z = v->offset[x]; z < v->offset[x + 1]; ++z) {
                        acc = acc + v->lhs[r * K + v->index[z]] * v->values[z];
                    }
                    buf[0][x] = acc;
                }
            }
            for (size_t x = 0; x < N; ++x) {
                out[(0 * R + r) * N + x] = buf[0][x];
            }
        }
    }
    else {
        for (size_t r = 0; r < R; ++r) {
            float buf[1][512];
            for (size_t base = 0; base < N; base += 64) {
                size_t limit = N - base < 64 ? N : base + 64;
                for (size_t inner = base; inner < limit; inner += 16) {
                    size_t end = limit - inner < 16 ? limit : inner + 16;
                    for (size_t x = inner; x < end; ++x) {
                         {
                            float acc = 0;
                            for (size_t z = v->offset[x]; z < v->offset[x + 1]; ++z) {
                                acc = acc + v->lhs[r * K + v->index[z]] * v->values[z];
                            }
                            buf[0][x] = acc;
                        }
                    }
                }
            }
            for (size_t x = 0; x < N; ++x) {
                out[(0 * R + r) * N + x] = buf[0][x];
            }
        }
    }
}
