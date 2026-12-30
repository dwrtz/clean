#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>
#include <pthread.h>
#include <stdlib.h>
typedef struct { const size_t *d, *s; const uint8_t *a, *b; uint32_t *out; size_t first, last; } cl_large_job;
static void *cl_large(void *arg) {
    cl_large_job *t = arg;
    const size_t *d = t->d, *s = t->s;
    const uint8_t *a = t->a, *b = t->b;
    uint32_t *out = t->out;
    (void)s;
    for (size_t i0 = t->first; i0 < t->last; ++i0) {
        for (size_t base = 0; base < d[1]; base += 64) {
            size_t limit = d[1] - base < 64 ? d[1] : base + 64;
            for (size_t inner = base; inner < limit; inner += 4) {
                size_t end = limit - inner < 4 ? limit : inner + 4;
                for (size_t i1 = inner; i1 < end; ++i1) {
                    uint32_t acc = 0;
                    size_t i2 = 0;
                    for (; d[2] - i2 >= 16; i2 += 16) {
                        uint8x16_t u = vld1q_u8(&a[i0 * s[0] + i2]);
                        uint8x16_t v = vld1q_u8(&b[i1 * s[1] + i2]);
                        uint8x16_t diff = vabdq_u8(u, v);
                        acc += vaddlvq_u16(vmull_u8(vget_low_u8(diff), vget_low_u8(diff)));
                        acc += vaddlvq_u16(vmull_u8(vget_high_u8(diff), vget_high_u8(diff)));
                    }
                    for (; i2 < d[2]; ++i2) {
                        int32_t diff = (int32_t)a[i0 * s[0] + i2] - (int32_t)b[i1 * s[1] + i2];
                        acc += (uint32_t)(diff * diff);
                    }
                    out[i0 * d[1] + i1] = acc;
                }
            }
        }
    }
    return NULL;
}
static inline void compute(const size_t *d, const size_t *s, const uint8_t *a, const uint8_t *b, uint32_t *out) {
    (void)s;
    if (d[0] < 32) {
        for (size_t i0 = 0; i0 < d[0]; ++i0) {
            for (size_t base = 0; base < d[1]; base += 64) {
                size_t limit = d[1] - base < 64 ? d[1] : base + 64;
                for (size_t inner = base; inner < limit; inner += 4) {
                    size_t end = limit - inner < 4 ? limit : inner + 4;
                    for (size_t i1 = inner; i1 < end; ++i1) {
                        uint32_t acc = 0;
                        size_t i2 = 0;
                        for (; d[2] - i2 >= 16; i2 += 16) {
                            uint8x16_t u = vld1q_u8(&a[i0 * s[0] + i2]);
                            uint8x16_t v = vld1q_u8(&b[i1 * s[1] + i2]);
                            uint8x16_t diff = vabdq_u8(u, v);
                            acc += vaddlvq_u16(vmull_u8(vget_low_u8(diff), vget_low_u8(diff)));
                            acc += vaddlvq_u16(vmull_u8(vget_high_u8(diff), vget_high_u8(diff)));
                        }
                        for (; i2 < d[2]; ++i2) {
                            int32_t diff = (int32_t)a[i0 * s[0] + i2] - (int32_t)b[i1 * s[1] + i2];
                            acc += (uint32_t)(diff * diff);
                        }
                        out[i0 * d[1] + i1] = acc;
                    }
                }
            }
        }
    }
    else {
        size_t cut = d[0] / 2;
        cl_large_job left = {d, s, a, b, out, 0, cut};
        cl_large_job right = {d, s, a, b, out, cut, d[0]};
        pthread_t thread;
        int launched = cut && !pthread_create(&thread, NULL, cl_large, &right);
        cl_large(&left);
        if (!launched) cl_large(&right);
        else if (pthread_join(thread, NULL)) abort();
    }
}
