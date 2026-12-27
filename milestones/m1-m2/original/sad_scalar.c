#include <stdint.h>

/*@ contract Sad.exact_v1; @*/
uint64_t sad_scalar(const uint8_t *a, const uint8_t *b, uint32_t n)
{
    uint64_t s = 0;
    uint32_t i = 0;
    while (i < n) {
        int d = (int)a[i] - (int)b[i];
        s += (uint64_t)(d < 0 ? -d : d);
        i++;
    }
    return s;
}
