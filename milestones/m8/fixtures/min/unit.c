#include <stddef.h>
#include <stdbool.h>

/*@ contract Demo.minimum; @*/
size_t smaller(size_t a, size_t b)
{
    if (a <= b) return a;
    return b;
}
