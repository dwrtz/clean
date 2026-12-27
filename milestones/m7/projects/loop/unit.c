#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct {
    size_t *bins;
    size_t width;
} Counters;

/*@ contract Counters.bump; @*/
bool bump(Counters *c, size_t i)
{
    if (i < c->width) {
        if (c->bins[i] == 18446744073709551615UL)
            return false;
        c->bins[i] = c->bins[i] + 1;
        return true;
    }
    if (i >= 2305843009213693951)
        return false;
    size_t *p = cl_alloc(i + 1);
    if (p == 0)
        return false;
    size_t j = 0;
    while (j < c->width) {
        p[j] = c->bins[j];
        j = j + 1;
    }
    p[i] = 1;
    cl_free(c->bins);
    c->bins = p;
    c->width = i + 1;
    return true;
}

/*@ contract Counters.lookup; @*/
size_t lookup(Counters *c, size_t i)
{
    if (i < c->width)
        return c->bins[i];
    return 0;
}

/*@ contract Counters.destroy; @*/
bool destroy(Counters *c)
{
    cl_free(c->bins);
    c->bins = 0;
    c->width = 0;
    return true;
}
