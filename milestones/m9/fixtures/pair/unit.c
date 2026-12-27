#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct {
    size_t *a;
    size_t *b;
} Pair;

/*@ contract Pair.replace; @*/
bool replace(Pair *s, size_t x)
{
    size_t *p = cl_alloc(1);
    if (p == 0)
        return false;
    size_t *q = cl_alloc(1);
    if (q == 0) {
        cl_free(p);
        return false;
    }
    p[0] = x;
    q[0] = x;
    cl_free(s->a);
    cl_free(s->b);
    s->a = p;
    s->b = q;
    return true;
}

/*@ contract Pair.destroy; @*/
bool drop(Pair *s)
{
    cl_free(s->a);
    s->a = 0;
    cl_free(s->b);
    s->b = 0;
    return true;
}
