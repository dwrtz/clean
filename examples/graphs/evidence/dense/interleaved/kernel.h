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
    for (size_t r = 0; r < R; ++r) {
        float buf[512][5];
        for (size_t base = 0; base < N; base += 64) {
            size_t limit = N - base < 64 ? N : base + 64;
            for (size_t inner = base; inner < limit; inner += 4) {
                size_t end = limit - inner < 4 ? limit : inner + 4;
                for (size_t x = inner; x < end; ++x) {
                     {
                        float acc = 0;
                        for (size_t z = 0; z < K; ++z) {
                            acc = acc + v->lhs[r * K + z] * v->rhs[x * K + z];
                        }
                        buf[x][0] = acc;
                    }
                    buf[x][1] = v->image[(0 * R + r) * N + x];
                    buf[x][2] = buf[x][0] + buf[x][1];
                    buf[x][3] = 0.0f;
                    buf[x][4] = fmaxf(buf[x][2], buf[x][3]);
                }
            }
        }
        for (size_t x = 0; x < N; ++x) {
            out[(0 * R + r) * N + x] = buf[x][4];
        }
    }
}
