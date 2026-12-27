#include <stdint.h>
#include <immintrin.h>

/*@ contract Sad.exact_v1; @*/
uint64_t sad_avx2(const uint8_t *a, const uint8_t *b, uint32_t n)
{
    __m256i acc = _mm256_setzero_si256();
    uint32_t i = 0;
    while (n - i >= 32u) {
        __m256i x, y;
        __builtin_memcpy(&x, a + i, sizeof x);
        __builtin_memcpy(&y, b + i, sizeof y);
        acc = _mm256_add_epi64(acc, _mm256_sad_epu8(x, y));
        i += 32u;
    }
    uint64_t lanes[4];
    __builtin_memcpy(lanes, &acc, sizeof lanes);
    uint64_t s = lanes[0] + lanes[1] + lanes[2] + lanes[3];
    while (i < n) {
        int d = (int)a[i] - (int)b[i];
        s += (uint64_t)(d < 0 ? -d : d);
        i++;
    }
    return s;
}
