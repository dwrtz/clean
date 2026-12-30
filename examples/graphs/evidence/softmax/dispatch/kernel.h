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
            float buf[6][512];
            for (size_t x = 0; x < N; ++x) {
                buf[0][x] = v->image[(0 * R + r) * N + x];
            }
             {
                float acc = buf[0][0];
                for (size_t j = 1; j < N; ++j) {
                    acc = fmaxf(acc, buf[0][j]);
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[1][x] = acc;
                }
            }
            for (size_t x = 0; x < N; ++x) {
                buf[2][x] = buf[0][x] - buf[1][x];
            }
            for (size_t x = 0; x < N; ++x) {
                buf[3][x] = expf(buf[2][x]);
            }
             {
                float acc = 0;
                for (size_t j = 0; j < N; ++j) {
                    acc = acc + buf[3][j];
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[4][x] = acc;
                }
            }
            for (size_t x = 0; x < N; ++x) {
                buf[5][x] = buf[3][x] / buf[4][x];
            }
            for (size_t x = 0; x < N; ++x) {
                out[(0 * R + r) * N + x] = buf[5][x];
            }
        }
    }
    else {
        for (size_t r = 0; r < R; ++r) {
            float buf[6][512];
            for (size_t base = 0; base < N; base += 64) {
                size_t limit = N - base < 64 ? N : base + 64;
                for (size_t inner = base; inner < limit; inner += 16) {
                    size_t end = limit - inner < 16 ? limit : inner + 16;
                    for (size_t x = inner; x < end; ++x) {
                        buf[0][x] = v->image[(0 * R + r) * N + x];
                    }
                }
            }
             {
                float acc = buf[0][0];
                for (size_t j = 1; j < N; ++j) {
                    acc = fmaxf(acc, buf[0][j]);
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[1][x] = acc;
                }
            }
            for (size_t base = 0; base < N; base += 64) {
                size_t limit = N - base < 64 ? N : base + 64;
                for (size_t inner = base; inner < limit; inner += 16) {
                    size_t end = limit - inner < 16 ? limit : inner + 16;
                    for (size_t x = inner; x < end; ++x) {
                        buf[2][x] = buf[0][x] - buf[1][x];
                        buf[3][x] = expf(buf[2][x]);
                    }
                }
            }
             {
                float acc = 0;
                for (size_t j = 0; j < N; ++j) {
                    acc = acc + buf[3][j];
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[4][x] = acc;
                }
            }
            for (size_t base = 0; base < N; base += 64) {
                size_t limit = N - base < 64 ? N : base + 64;
                for (size_t inner = base; inner < limit; inner += 16) {
                    size_t end = limit - inner < 16 ? limit : inner + 16;
                    for (size_t x = inner; x < end; ++x) {
                        buf[5][x] = buf[3][x] / buf[4][x];
                    }
                }
            }
            for (size_t x = 0; x < N; ++x) {
                out[(0 * R + r) * N + x] = buf[5][x];
            }
        }
    }
}
