#include <stddef.h>
#include <stdbool.h>

typedef struct {
    size_t *data;
    size_t cap;
    size_t len;
} Bag;

/*@ contract Bag.insert; @*/
bool bag_insert(Bag *b, size_t x)
{
    if (b->len >= b->cap)
        return false;
    b->data[b->len] = x;
    b->len = b->len + 1;
    return true;
}

/*@ contract Bag.erase; @*/
bool bag_erase(Bag *b, size_t i)
{
    if (i >= b->len)
        return false;
    b->len = b->len - 1;
    b->data[i] = b->data[b->len];
    return true;
}

/*@ contract Bag.clear; @*/
bool bag_clear(Bag *b)
{
    b->len = 0;
    return true;
}

/*@ contract Bag.peek; @*/
bool bag_peek(Bag *b, size_t i, size_t *out)
{
    if (i >= b->len)
        return false;
    out[0] = b->data[i];
    return true;
}
