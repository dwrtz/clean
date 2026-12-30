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
        float buf[17][512];
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[0][x] = v->image[(0 * R + r) * N + x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[1][x] = v->image[(1 * R + r) * N + x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[2][x] = v->image[(0 * R + r) * N + (x ? x - 1 : 0)];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[3][x] = v->image[(0 * R + r) * N + (x + 1 < N ? x + 1 : x)];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[4][x] = v->image[(0 * R + (r ? r - 1 : 0)) * N + x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[5][x] = v->image[(0 * R + (r + 1 < R ? r + 1 : r)) * N + x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[6][x] = 2.0f;
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[7][x] = 4.0f;
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[8][x] = buf[2][x] + buf[3][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[9][x] = buf[4][x] + buf[5][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[10][x] = buf[8][x] + buf[9][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[11][x] = buf[7][x] * buf[0][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[12][x] = buf[10][x] - buf[11][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[13][x] = buf[12][x] / buf[7][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[14][x] = buf[6][x] * buf[0][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[15][x] = buf[14][x] - buf[1][x];
                }
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 16) {
                size_t end = limit - inner < 16 ? limit : inner + 16;
                for (size_t x = inner; x < end; ++x) {
                    buf[16][x] = buf[15][x] + buf[13][x];
                }
            }
        }
        for (size_t x = 0; x < N; ++x) {
            out[(0 * R + r) * N + x] = buf[16][x];
        }
    }
}
