#include <stddef.h>
#include <stdbool.h>

/*@ contract Demo.fill; @*/
size_t fill(size_t *dst, size_t n, size_t x)
{
    size_t i = 0;
    while (i < n) {
        dst[i] = x;
        i = i + 1;
    }
    return i;
}
