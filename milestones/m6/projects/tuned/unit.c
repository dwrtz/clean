#include <stddef.h>
#include <stdbool.h>

/*@ contract Sorted.lower_bound; @*/
size_t lower_bound(const size_t *keys, size_t n, size_t x)
{
    if (n <= 64) {
        size_t i = 0;
        while (i < n && keys[i] < x)
            i = i + 1;
        return i;
    }

    size_t lo = 0;
    size_t hi = n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (keys[mid] < x)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}
