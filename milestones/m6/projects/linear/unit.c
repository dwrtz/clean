#include <stddef.h>
#include <stdbool.h>

/*@ contract Sorted.lower_bound; @*/
size_t lower_bound(const size_t *keys, size_t n, size_t x)
{
    size_t i = 0;
    while (i < n && keys[i] < x)
        i = i + 1;
    return i;
}
