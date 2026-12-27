#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct {
    size_t *keys;
    size_t *values;
    size_t cap;
} Table;

/*@ contract Table.put; @*/
bool table_put(Table *t, size_t k, size_t v)
{
    if (k == 0)
        return false;
    size_t i = k % 64;
    while (i < t->cap && t->keys[i] != 0 && t->keys[i] != k)
        i = i + 64;

    if (i >= t->cap) {
        if (t->cap > 1152921504606846975UL)
            return false;
        size_t n = 64;
        if (t->cap != 0)
            n = t->cap * 2;
        size_t *p = cl_alloc(n);
        if (p == 0)
            return false;
        size_t *q = cl_alloc(n);
        if (q == 0) {
            cl_free(p); t->values[0] = 0;
            return false;
        }
        cl_copy(p, t->keys, t->cap);
        cl_copy(q, t->values, t->cap);
        cl_free(t->keys);
        cl_free(t->values);
        t->keys = p;
        t->values = q;
        t->cap = n;
    }
    t->keys[i] = k;
    t->values[i] = v;
    return true;
}

/*@ contract Table.get; @*/
bool table_get(Table *t, size_t k, size_t *out)
{
    if (k == 0)
        return false;
    size_t i = k % 64;
    while (i < t->cap && t->keys[i] != 0 && t->keys[i] != k)
        i = i + 64;

    if (i >= t->cap || t->keys[i] == 0)
        return false;
    out[0] = t->values[i];
    return true;
}

/*@ contract Table.destroy; @*/
bool table_destroy(Table *t)
{
    cl_free(t->keys);
    t->keys = 0;
    cl_free(t->values);
    t->values = 0;
    t->cap = 0;
    return true;
}
