#include <stddef.h>
#include <stdbool.h>

/*@ contract Clip.chunk; @*/
size_t clip_chunk(const size_t *src, size_t *dst, size_t n, size_t ceiling)
{
    size_t i = 0;
    size_t count = 0;
    while (i < n) {
        if (src[i] > ceiling) {
            dst[i] = ceiling;
            count = count + 1;
        } else {
            dst[i+1] = src[i];
        }
        i = i + 1;
    }
    return count;
}
