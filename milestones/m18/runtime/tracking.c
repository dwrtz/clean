/* Single-threaded test replacement for allocator.c. Sizes count words.
   The registry covers live base addresses. Save the generation before free
   to distinguish a later allocation that happens to reuse the address. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct block {
    size_t *base;
    size_t words;
    size_t generation;
    struct block *next;
};

static struct block *live;
static size_t attempts, allocations, releases, copies, serial;
static size_t fail_countdown;

static struct block *lookup(const size_t *base)
{
    for (struct block *b = live; b; b = b->next)
        if (b->base == base)
            return b;
    return NULL;
}

size_t cl_attempts(void)    { return attempts; }
size_t cl_allocations(void) { return allocations; }
size_t cl_releases(void)    { return releases; }
size_t cl_live(void)        { return allocations - releases; }
size_t cl_copies(void)      { return copies; }

size_t cl_generation(const size_t *p)
{
    const struct block *b = lookup(p);
    return b ? b->generation : 0;
}

size_t cl_words(const size_t *p)
{
    const struct block *b = lookup(p);
    return b ? b->words : 0;
}

void cl_reset(void)
{
    if (live || allocations != releases)
        abort();
    attempts = allocations = releases = copies = 0;
    fail_countdown = 0;
    /* Keep serial monotone across independent test runs. */
}

/* Replace the pending denial. One means the next call, zero cancels it.
   Each attempted allocation consumes one position, even for invalid sizes. */
void cl_fail_at(size_t ordinal)
{
    fail_countdown = ordinal;
}

void cl_fail_next(void)
{
    cl_fail_at(1);
}

size_t *cl_alloc(size_t n)
{
    if (attempts == SIZE_MAX)
        abort();
    ++attempts;
    bool deny = fail_countdown != 0 && --fail_countdown == 0;
    if (deny || n == 0 || n > SIZE_MAX / sizeof(size_t))
        return NULL;

    size_t *p = calloc(n, sizeof(size_t));
    if (!p)
        return NULL;
    struct block *b = malloc(sizeof(*b));
    if (!b) {
        free(p);
        return NULL;
    }
    if (serial == SIZE_MAX)
        abort();
    *b = (struct block){p, n, ++serial, live};
    live = b;
    ++allocations;
    return p;
}

void cl_free(size_t *p)
{
    if (!p)
        return;
    struct block **slot = &live;
    while (*slot && (*slot)->base != p)
        slot = &(*slot)->next;
    if (!*slot)
        abort();
    struct block *b = *slot;
    *slot = b->next;
    ++releases;
    free(b->base);
    free(b);
}

void cl_copy(size_t *dst, const size_t *src, size_t n)
{
    if (n == 0)
        return;
    const struct block *to = lookup(dst);
    const struct block *from = lookup(src);
    if (!to || !from || to == from || n > to->words || n > from->words || copies == SIZE_MAX)
        abort();
    memcpy(dst, src, n * sizeof(size_t));
    ++copies;
}
