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
#include <pthread.h>
#include <stdlib.h>
typedef struct { const CleanView *v; float *out; size_t first, last; } cl_large_job;
static void *cl_large(void *arg) {
    #pragma clang fp contract(off) reassociate(off)
    cl_large_job *t = arg;
    const CleanView *v = t->v;
    float *out = t->out;
    const size_t R = v->rows, N = v->cols, K = v->depth;
    (void)R; (void)K;
    for (size_t r = t->first; r < t->last; ++r) {
        float buf[14][512];
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 8) {
                size_t end = limit - inner < 8 ? limit : inner + 8;
                for (size_t x = inner; x < end; ++x) {
                    buf[0][x] = v->image[(0 * R + r) * N + x];
                    buf[1][x] = (float)N;
                }
            }
        }
         {
            float acc = 0;
            for (size_t j = 0; j < N; ++j) {
                acc = acc + buf[0][j];
            }
            for (size_t x = 0; x < N; ++x) {
                buf[2][x] = acc;
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 8) {
                size_t end = limit - inner < 8 ? limit : inner + 8;
                for (size_t x = inner; x < end; ++x) {
                    buf[3][x] = buf[2][x] / buf[1][x];
                    buf[4][x] = buf[0][x] - buf[3][x];
                    buf[5][x] = buf[4][x] * buf[4][x];
                }
            }
        }
         {
            float acc = 0;
            for (size_t j = 0; j < N; ++j) {
                acc = acc + buf[5][j];
            }
            for (size_t x = 0; x < N; ++x) {
                buf[6][x] = acc;
            }
        }
        for (size_t base = 0; base < N; base += 128) {
            size_t limit = N - base < 128 ? N : base + 128;
            for (size_t inner = base; inner < limit; inner += 8) {
                size_t end = limit - inner < 8 ? limit : inner + 8;
                for (size_t x = inner; x < end; ++x) {
                    buf[7][x] = buf[6][x] / buf[1][x];
                    buf[8][x] = 1.0f;
                    buf[9][x] = 65536.0f;
                    buf[10][x] = buf[8][x] / buf[9][x];
                    buf[11][x] = buf[7][x] + buf[10][x];
                    buf[12][x] = sqrtf(buf[11][x]);
                    buf[13][x] = buf[4][x] / buf[12][x];
                }
            }
        }
        for (size_t x = 0; x < N; ++x) {
            out[(0 * R + r) * N + x] = buf[13][x];
        }
    }
    return NULL;
}
static inline void compute(const CleanView *v, float *restrict out) {
    #pragma clang fp contract(off) reassociate(off)
    const size_t R = v->rows, N = v->cols, K = v->depth;
    (void)R; (void)K;
    if (!R || !N) return;
    if (R < 32) {
        for (size_t r = 0; r < R; ++r) {
            float buf[14][512];
            for (size_t base = 0; base < N; base += 128) {
                size_t limit = N - base < 128 ? N : base + 128;
                for (size_t inner = base; inner < limit; inner += 8) {
                    size_t end = limit - inner < 8 ? limit : inner + 8;
                    for (size_t x = inner; x < end; ++x) {
                        buf[0][x] = v->image[(0 * R + r) * N + x];
                        buf[1][x] = (float)N;
                    }
                }
            }
             {
                float acc = 0;
                for (size_t j = 0; j < N; ++j) {
                    acc = acc + buf[0][j];
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[2][x] = acc;
                }
            }
            for (size_t base = 0; base < N; base += 128) {
                size_t limit = N - base < 128 ? N : base + 128;
                for (size_t inner = base; inner < limit; inner += 8) {
                    size_t end = limit - inner < 8 ? limit : inner + 8;
                    for (size_t x = inner; x < end; ++x) {
                        buf[3][x] = buf[2][x] / buf[1][x];
                        buf[4][x] = buf[0][x] - buf[3][x];
                        buf[5][x] = buf[4][x] * buf[4][x];
                    }
                }
            }
             {
                float acc = 0;
                for (size_t j = 0; j < N; ++j) {
                    acc = acc + buf[5][j];
                }
                for (size_t x = 0; x < N; ++x) {
                    buf[6][x] = acc;
                }
            }
            for (size_t base = 0; base < N; base += 128) {
                size_t limit = N - base < 128 ? N : base + 128;
                for (size_t inner = base; inner < limit; inner += 8) {
                    size_t end = limit - inner < 8 ? limit : inner + 8;
                    for (size_t x = inner; x < end; ++x) {
                        buf[7][x] = buf[6][x] / buf[1][x];
                        buf[8][x] = 1.0f;
                        buf[9][x] = 65536.0f;
                        buf[10][x] = buf[8][x] / buf[9][x];
                        buf[11][x] = buf[7][x] + buf[10][x];
                        buf[12][x] = sqrtf(buf[11][x]);
                        buf[13][x] = buf[4][x] / buf[12][x];
                    }
                }
            }
            for (size_t x = 0; x < N; ++x) {
                out[(0 * R + r) * N + x] = buf[13][x];
            }
        }
    }
    else {
        size_t cut = R / 2;
        cl_large_job left = {v, out, 0, cut};
        cl_large_job right = {v, out, cut, R};
        pthread_t thread;
        int launched = cut && !pthread_create(&thread, NULL, cl_large, &right);
        cl_large(&left);
        if (!launched) cl_large(&right);
        else if (pthread_join(thread, NULL)) abort();
    }
}
