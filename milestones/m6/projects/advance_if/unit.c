#include <stddef.h>
#include <stdbool.h>

/*@ contract Cursor.advance; @*/
size_t advance(size_t pos, size_t cap)
{
    size_t next = pos + 1;
    if (next == cap) return 0;
    return next;
}
