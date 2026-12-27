/* Independent stateful tests. A tracking build denies every growth attempt
   once, checks the unchanged state, then repeats the ordinary operation.
   A production build runs the same ordinary operations without injection. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef STACK
typedef struct { size_t *data; size_t len, cap; } Object;
bool push(Object *, size_t);
bool pop(Object *, size_t *);
static size_t *base(Object *s) { return s->data; }
#else
typedef struct { size_t *bins; size_t width; } Object;
bool bump(Object *, size_t);
size_t lookup(Object *, size_t);
static size_t *base(Object *s) { return s->bins; }
#endif
bool destroy(Object *);

#ifdef TRACK
void cl_reset(void);
void cl_fail_next(void);
size_t cl_attempts(void);
size_t cl_allocations(void);
size_t cl_releases(void);
size_t cl_live(void);
size_t cl_copies(void);
size_t cl_words(const size_t *);
size_t cl_generation(const size_t *);
#endif

enum { OWNERS = 4, MAX = 1024, STEPS = 50000, SEED = 0x4579ab };
static const size_t left = 0x897aed1218f645eaUL, right = 0x496f08763be95a23UL;
typedef struct {
    size_t words[MAX], len, capacity, generation;
    uintptr_t address;
} Model;
static struct { size_t lo; Object obj; size_t hi; } boxes[OWNERS];
static Model models[OWNERS];
static size_t calls, writes, reads, destroys, rejected, injected, issued, released, copies;
static size_t peak, reused, overflow, too_large;
static bool used[OWNERS];

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr,"line %d after %zu calls: %s\n", __LINE__, calls, #test); \
    exit(EXIT_FAILURE); } } while (0)

static size_t random_word(void)
{
    static uint64_t value = SEED;
    value ^= value << 13;
    value ^= value >> 7;
    value ^= value << 17;
    return value;
}

static void check_all(void)
{
    ++calls;
    size_t live = 0;
    for (size_t i = 0; i < OWNERS; ++i) {
        Object *obj = &boxes[i].obj;
        Model *m = &models[i];
        size_t *p = base(obj);
        CHECK(boxes[i].lo == left && boxes[i].hi == right);
#ifdef STACK
        CHECK(obj->cap == m->capacity && obj->len == m->len);
#else
        CHECK(obj->width == m->capacity);
#endif
        CHECK((uintptr_t)p == m->address && (p != NULL) == (m->capacity != 0));
#ifdef TRACK
        CHECK(cl_generation(p) == m->generation && cl_words(p) == m->capacity);
#endif
        if (p) {
            ++live;
            for (size_t j = 0; j < i; ++j) CHECK(models[j].address != m->address);
            CHECK(!memcmp(p, m->words, m->capacity * sizeof(*p)));
        }
    }
    CHECK(issued == live + released);
    if (live > peak) peak = live;
#ifdef TRACK
    CHECK(cl_live() == live && cl_allocations() == issued && cl_releases() == released);
    CHECK(cl_attempts() == issued + injected);
#ifdef LOOP
    CHECK(cl_copies() == 0);
#else
    CHECK(cl_copies() == copies);
#endif
#endif
}

static void grew(size_t i, size_t n)
{
    Model *m = &models[i];
    uintptr_t address = (uintptr_t)base(&boxes[i].obj);
    /* New storage must be allocated while the old block is still live. */
    CHECK(n > m->capacity && n <= MAX && address && address != m->address);
    if (m->capacity) {
        ++released;
        ++copies;
    } else {
        if (used[i]) ++reused;
        used[i] = true;
    }
    m->capacity = n;
    m->address = address;
    m->generation = ++issued;
}

static void drop(size_t i)
{
    CHECK(destroy(&boxes[i].obj));
    ++destroys;
    if (models[i].capacity) ++released;
    models[i] = (Model){0};
    check_all();
}

#ifdef STACK
static void write_one(size_t i, size_t x)
{
    Model *m = &models[i];
    Object *s = &boxes[i].obj;
    bool full = m->len == m->capacity;
    CHECK(m->len < MAX);
#ifdef TRACK
    if (full) {
        cl_fail_next();
        CHECK(!push(s, x));
        ++injected;
        check_all();
    }
#endif
    CHECK(push(s, x));
    if (full) grew(i, m->capacity ? 2*m->capacity : 4);
    m->words[m->len++] = x;
    ++writes;
    check_all();
}

static void read_one(size_t i)
{
    Model *m = &models[i];
    size_t out[] = {left, random_word(), random_word(), right}, expected[4];
    memcpy(expected, out, sizeof out);
    bool success = m->len > 0;
    if (success) expected[1] = m->words[--m->len];
    else ++rejected;
    CHECK(pop(&boxes[i].obj, out+1) == success);
    CHECK(!memcmp(expected, out, sizeof out));
    ++reads;
    /* The popped word remains in storage. In particular, an empty stack
       may still own a block with nonzero stale contents. */
    check_all();
}

static void exercise(void)
{
    for (size_t i = 0; i < OWNERS; ++i) {
        read_one(i);
        for (size_t j = 0; j < MAX; ++j) write_one(i, j ? random_word() : SIZE_MAX);
    }
    for (size_t i = 0; i < OWNERS; ++i) {
        while (models[i].len) read_one(i);
        read_one(i);
        drop(i);
        drop(i);
        write_one(i, 0);
    }
    for (size_t step = 0; step < STEPS; ++step) {
        size_t i = random_word()%OWNERS, op = random_word()%100;
        if (op < 2) drop(i);
        else if (op < 60 && models[i].len < MAX) write_one(i, random_word());
        else read_one(i);
    }
}
#else
static void write_one(size_t i, size_t k)
{
    Model *m = &models[i];
    Object *c = &boxes[i].obj;
    bool invalid = k >= SIZE_MAX / sizeof(size_t);
    bool grow = !invalid && k >= m->capacity;
    bool saturated = k < m->capacity && m->words[k] == SIZE_MAX;
    CHECK(invalid || k < MAX);
#ifdef TRACK
    if (grow) {
        cl_fail_next();
        CHECK(!bump(c, k));
        ++injected;
        check_all();
    }
#endif
    bool ok = !invalid && !saturated;
    CHECK(bump(c, k) == ok);
    if (grow) grew(i, k+1);
    if (ok) ++m->words[k];
    else ++rejected;
    overflow += saturated;
    too_large += invalid;
    ++writes;
    check_all();
}

static void read_one(size_t i, size_t k)
{
    Model *m = &models[i];
    size_t want = k < m->capacity ? m->words[k] : 0;
    CHECK(lookup(&boxes[i].obj, k) == want);
    ++reads;
    check_all();
}

static void exercise(void)
{
    for (size_t i = 0; i < OWNERS; ++i) {
        read_one(i, 0);
        write_one(i, 0);
        /* Directly seed a valid near-overflow boundary state. */
        models[i].words[0] = boxes[i].obj.bins[0] = SIZE_MAX-1;
        write_one(i, 0);
        write_one(i, 0);
        for (size_t j = 1; j < MAX; j *= 2) write_one(i, j);
        read_one(i, 0);
        write_one(i, SIZE_MAX/8);
        write_one(i, SIZE_MAX);
#ifdef TRACK
        /* The largest valid request goes only to the failing allocator. */
        cl_fail_next();
        CHECK(!bump(&boxes[i].obj, SIZE_MAX/8-1));
        ++injected;
        check_all();
#endif
    }
    for (size_t i = 0; i < OWNERS; ++i) {
        drop(i);
        drop(i);
        write_one(i, MAX-1);
        read_one(i, MAX-2);
    }
    for (size_t step = 0; step < STEPS; ++step) {
        size_t i = random_word()%OWNERS, k = random_word()%MAX, op = random_word()%100;
        if (op < 3) drop(i);
        else if (op < 66) write_one(i, op == 3 ? SIZE_MAX : k);
        else read_one(i, op == 99 ? SIZE_MAX : k);
    }
    CHECK(overflow >= OWNERS && too_large >= 2*OWNERS);
}
#endif

int main(void)
{
#ifdef TRACK
    cl_reset();
#endif
    for (size_t i = 0; i < OWNERS; ++i) {
        boxes[i].lo = left;
        boxes[i].hi = right;
    }
    exercise();
    for (size_t i = 0; i < OWNERS; ++i) drop(i);
    CHECK(peak == OWNERS && reused >= OWNERS && issued == released);
    CHECK(calls == reads + writes + destroys + injected);
    printf("{\"calls\":%zu,\"seed\":%u,\"reads\":%zu,\"writes\":%zu,\"destroy\":%zu,"
           "\"rejected\":%zu,\"injected\":%zu,\"overflow\":%zu,\"oversize\":%zu,"
           "\"model_allocations\":%zu,\"model_releases\":%zu,\"model_copies\":%zu,"
           "\"peak_owners\":%zu,\"reused\":%zu,\"live_after_teardown\":%zu}\n",
           calls, (unsigned)SEED, reads, writes, destroys, rejected, injected, overflow,
           too_large, issued, released, copies, peak, reused, issued-released);
}
