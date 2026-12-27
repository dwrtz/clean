#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct {
    size_t *data;
    size_t len;
    size_t cap;
} Stack;

/*@ contract Stack.push; @*/
bool push(Stack *s, size_t x)
{
    if (s->len == s->cap) {
        if (s->cap > 1152921504606846975UL)
            return false;
        size_t k = 4;
        if (s->cap != 0)
            k = s->cap * 2;
        size_t *p = cl_alloc(k);
        if (p == 0)
            return false;
        size_t *old = s->data;
        cl_copy(p, s->data, s->len);
        cl_free(s->data);
        s->data = p;
        s->data[0] = old[0];
        s->cap = k;
    }
    s->data[s->len] = x;
    s->len = s->len + 1;
    return true;
}

/*@ contract Stack.pop; @*/
bool pop(Stack *s, size_t *out)
{
    if (s->len == 0)
        return false;
    s->len = s->len - 1;
    out[0] = s->data[s->len];
    return true;
}

/*@ contract Stack.destroy; @*/
bool destroy(Stack *s)
{
    cl_free(s->data);
    s->data = 0;
    s->len = 0;
    s->cap = 0;
    return true;
}
