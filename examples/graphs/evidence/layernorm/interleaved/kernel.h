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
        float buf[512][14];
        for (size_t base = 0; base < N; base += 64) {
            size_t limit = N - base < 64 ? N : base + 64;
            for (size_t inner = base; inner < limit; inner += 4) {
                size_t end = limit - inner < 4 ? limit : inner + 4;
                for (size_t x = inner; x < end; ++x) {
                    buf[x][0] = v->image[(0 * R + r) * N + x];
                    buf[x][1] = (float)N;
                }
            }
        }
         {
            float acc = 0;
            for (size_t j = 0; j < N; ++j) {
                acc = acc + buf[j][0];
            }
            for (size_t x = 0; x < N; ++x) {
                buf[x][2] = acc;
            }
        }
        for (size_t base = 0; base < N; base += 64) {
            size_t limit = N - base < 64 ? N : base + 64;
            for (size_t inner = base; inner < limit; inner += 4) {
                size_t end = limit - inner < 4 ? limit : inner + 4;
                for (size_t x = inner; x < end; ++x) {
                    buf[x][3] = buf[x][2] / buf[x][1];
                    buf[x][4] = buf[x][0] - buf[x][3];
                    buf[x][5] = buf[x][4] * buf[x][4];
                }
            }
        }
         {
            float acc = 0;
            for (size_t j = 0; j < N; ++j) {
                acc = acc + buf[j][5];
            }
            for (size_t x = 0; x < N; ++x) {
                buf[x][6] = acc;
            }
        }
        for (size_t base = 0; base < N; base += 64) {
            size_t limit = N - base < 64 ? N : base + 64;
            for (size_t inner = base; inner < limit; inner += 4) {
                size_t end = limit - inner < 4 ? limit : inner + 4;
                for (size_t x = inner; x < end; ++x) {
                    buf[x][7] = buf[x][6] / buf[x][1];
                    buf[x][8] = 1.0f;
                    buf[x][9] = 65536.0f;
                    buf[x][10] = buf[x][8] / buf[x][9];
                    buf[x][11] = buf[x][7] + buf[x][10];
                    buf[x][12] = sqrtf(buf[x][11]);
                    buf[x][13] = buf[x][4] / buf[x][12];
                }
            }
        }
        for (size_t x = 0; x < N; ++x) {
            out[(0 * R + r) * N + x] = buf[x][13];
        }
    }
}
