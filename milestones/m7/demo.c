/* Link this driver with the verified stack object and one allocator object. */
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

typedef struct { size_t *data; size_t len; size_t cap; } Stack;
bool push(Stack *, size_t);
bool pop(Stack *, size_t *);
bool destroy(Stack *);

int main(void) {
    Stack s = {0};
    for (size_t i = 1; i <= 10; ++i)
        if (!push(&s, i)) {
            destroy(&s);
            return 1;
        }
    printf("Length %zu, capacity %zu\n", s.len, s.cap);
    size_t x = 0;
    for (size_t expected = 10; expected; --expected) {
        if (!pop(&s, &x) || x != expected) {
            destroy(&s);
            return 2;
        }
        printf("%zu%c", x, expected == 1 ? '\n' : ' ');
    }
    if (!destroy(&s) || s.data || s.len || s.cap) return 3;
    puts("Destroyed");
    return 0;
}
