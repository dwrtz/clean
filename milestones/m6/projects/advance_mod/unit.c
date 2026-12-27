#include <stddef.h>
#include <stdbool.h>

/*@ contract Cursor.advance; @*/
size_t advance(size_t pos, size_t cap)
{
    return (pos + 1) % cap;
}
