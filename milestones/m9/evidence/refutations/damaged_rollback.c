#include <stddef.h>
#include <stdbool.h>
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);

typedef struct {
    size_t *keys;
    size_t *values;
    size_t cap;
    size_t used;
} Table;

/*@ contract Table.put; @*/
bool table_put(Table *t, size_t k, size_t v)
{
    if (k == 0)
        return false;
    size_t i = 0;
    if (t->cap != 0) {
        i = k % t->cap;
        while (t->keys[i] != 0 && t->keys[i] != k) {
            i = i + 1;
            if (i == t->cap)
                i = 0;
        }
        if (t->keys[i] == k) {
            t->values[i] = v;
            return true;
        }
    }

    if (t->used >= t->cap / 2) {
        if (t->cap > 1152921504606846975UL)
            return false;
        size_t n = 15;
        if (t->cap != 0)
            n = t->cap * 2 + 1;
        size_t *p = cl_alloc(n);
        if (p == 0)
            return false;
        size_t *q = cl_alloc(n);
        if (q == 0) {
            cl_free(p); t->values[0] = 0;
            return false;
        }
        size_t j = 0;
        while (j < t->cap) {
            if (t->keys[j] != 0) {
                size_t h = t->keys[j] % n;
                while (p[h] != 0) {
                    h = h + 1;
                    if (h == n)
                        h = 0;
                }
                p[h] = t->keys[j];
                q[h] = t->values[j];
            }
            j = j + 1;
        }
        cl_free(t->keys);
        cl_free(t->values);
        t->keys = p;
        t->values = q;
        t->cap = n;
        i = k % n;
        while (t->keys[i] != 0) {
            i = i + 1;
            if (i == n)
                i = 0;
        }
    }
    t->keys[i] = k;
    t->values[i] = v;
    t->used = t->used + 1;
    return true;
}

/*@ contract Table.get; @*/
bool table_get(Table *t, size_t k, size_t *out)
{
    if (k == 0 || t->cap == 0)
        return false;
    size_t i = k % t->cap;
    while (t->keys[i] != 0 && t->keys[i] != k) {
        i = i + 1;
        if (i == t->cap)
            i = 0;
    }
    if (t->keys[i] == 0)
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
    t->used = 0;
    return true;
}
