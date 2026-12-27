#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct { size_t *mem; } Slot;

/*@ contract Slot.replace; @*/
bool replace(Slot *s, size_t x)
{
    size_t *p = cl_alloc(1);
    if (p == 0) return false;
    p[0] = x;
    cl_free(s->mem);
    s->mem = p;
    return true;
}

/*@ contract Slot.destroy; @*/
bool drop(Slot *s)
{
    cl_free(s->mem);
    s->mem = 0;
    return true;
}
