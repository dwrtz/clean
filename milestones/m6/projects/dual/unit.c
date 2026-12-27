#include <stddef.h>
#include <stdbool.h>

typedef struct {
    size_t *data;
    size_t cap;
    size_t left;
    size_t right;
} Dual;

/*@ contract Dual.push_left; @*/
bool push_left(Dual *s, size_t x)
{
    if (s->left + s->right == s->cap)
        return false;
    s->data[s->left] = x;
    s->left = s->left + 1;
    return true;
}

/*@ contract Dual.push_right; @*/
bool push_right(Dual *s, size_t x)
{
    if (s->left + s->right == s->cap)
        return false;
    s->data[s->cap - s->right - 1] = x;
    s->right = s->right + 1;
    return true;
}

/*@ contract Dual.pop_left; @*/
bool pop_left(Dual *s, size_t *out)
{
    if (s->left == 0)
        return false;
    out[0] = s->data[s->left - 1];
    s->left = s->left - 1;
    return true;
}

/*@ contract Dual.pop_right; @*/
bool pop_right(Dual *s, size_t *out)
{
    if (s->right == 0)
        return false;
    out[0] = s->data[s->cap - s->right];
    s->right = s->right - 1;
    return true;
}
