/* Model state is independent of the C objects. Each step also checks a
   snapshot of the entire backing store, including holes, tail and guards. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { size_t *data; size_t cap, left, right; } Dual;
typedef struct { size_t *data; size_t cap, len; } Bag;
bool push_left(Dual *, size_t);
bool push_right(Dual *, size_t);
bool pop_left(Dual *, size_t *);
bool pop_right(Dual *, size_t *);
bool bag_insert(Bag *, size_t);
bool bag_erase(Bag *, size_t);
bool bag_clear(Bag *);
bool bag_peek(Bag *, size_t, size_t *);

enum { MAX = 127, WORDS = MAX + 5, RANDOM_STEPS = 12000, SEED = 0x6ac1e2 };
static const size_t caps[] = {0,1,2,3,7,16,31,64,MAX};
static const size_t lo = 0x91aef7280325d98eUL, hi = 0xeab5be4fd131dcc8UL;
static size_t calls[8], rejects[8], capacity, step;

#define CHECK(e) do { if (!(e)) { \
    fprintf(stderr,"check %s failed at line %d, capacity %zu, step %zu\n", \
            #e,__LINE__,capacity,step); exit(EXIT_FAILURE); } } while (0)

static size_t random_word(void)
{
    static uint64_t state = SEED;
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static void check_result(unsigned op, bool got, bool want)
{
    CHECK(got == want);
    ++calls[op];
    rejects[op] += !got;
}

static void test_dual(void)
{
    /* Both model stacks grow in insertion order. */
    size_t stack[2][MAX], n[2] = {0,0}, data[WORDS], expected[WORDS];
    for (size_t k=0; k<WORDS; ++k) data[k] = random_word();
    struct { size_t before; Dual d; size_t after; } box =
        {lo, {data+1,capacity,0,0}, hi};
    Dual *d = &box.d;
    size_t phase = capacity + 2;
    for (step=0; step<2*phase+RANDOM_STEPS; ++step) {
        /* Fill from both ends, overfill, drain and attempt empty pops. */
        unsigned op = step < phase ? step%2 :
                      step < 2*phase ? 2+(step-phase)%2 : random_word()%4;
        unsigned side = op%2;
        bool push = op < 2;
        size_t x = random_word(), out[] = {lo,random_word(),random_word(),hi};
        size_t want[4];
        memcpy(want,out,sizeof out);
        memcpy(expected,data,sizeof data);
        bool ok = push ? n[0]+n[1]<capacity : n[side]>0;
        if (ok) {
            if (push) stack[side][n[side]++] = x;
            else want[1] = stack[side][--n[side]];
        }
        bool got = op == 0 ? push_left(d,x) : op == 1 ? push_right(d,x) :
                   op == 2 ? pop_left(d,out+1) : pop_right(d,out+1);
        check_result(op,got,ok);
        CHECK(box.before == lo && box.after == hi);
        CHECK(d->data == data+1 && d->cap == capacity);
        CHECK(d->left == n[0] && d->right == n[1] && d->left+d->right <= capacity);
        CHECK(!memcmp(out,want,sizeof out));
        for (size_t i=0; i<n[0]; ++i) expected[i+1] = stack[0][i];
        for (size_t i=0; i<n[1]; ++i) expected[capacity-i] = stack[1][i];
        CHECK(!memcmp(data,expected,sizeof data));
    }
}

/* A small key space forces duplicates, including zero and extreme words. */
enum { KEYS = 16 };
static size_t token(size_t id)
{
    return id == 0 ? SIZE_MAX : id == 1 ? (size_t)1 << 63 : id-2;
}

static size_t key(size_t value)
{
    if (value == SIZE_MAX) return 0;
    if (value == ((size_t)1 << 63)) return 1;
    CHECK(value < KEYS-2);
    return value+2;
}

static void test_bag(void)
{
    size_t n = 0, counts[KEYS] = {0}, data[WORDS], expected[WORDS];
    for (size_t k=0; k<WORDS; ++k) data[k] = random_word();
    struct { size_t before; Bag b; size_t after; } box =
        {lo, {data+1,capacity,0}, hi};
    Bag *b = &box.b;
    for (step=0; step<capacity+2+RANDOM_STEPS; ++step) {
        unsigned r = random_word()%100;
        unsigned op = step < capacity+2 || r<38 ? 0 : r<76 ? 1 : r<79 ? 2 : 3;
        size_t id = random_word()%KEYS, x = token(id);
        size_t pick = random_word()%8;
        size_t i = pick == 0 ? SIZE_MAX : pick == 1 ? n : !n ? 0 :
                   pick == 2 ? n-1 : random_word()%n;
        size_t out[] = {lo,random_word(),random_word(),hi}, want[4];
        memcpy(want,out,sizeof out);
        memcpy(expected,data,sizeof data);
        bool ok = op == 0 ? n < capacity : op == 2 || i < n;
        if (ok) {
            if (op == 0) {
                ++counts[id];
                expected[++n] = x;
            } else if (op == 1) {
                size_t removed = key(expected[i+1]);
                CHECK(counts[removed] > 0);
                --counts[removed];
                expected[i+1] = expected[n--];
            } else if (op == 2) {
                memset(counts,0,sizeof counts);
                n = 0;
            } else want[1] = expected[i+1];
        }
        bool got = op == 0 ? bag_insert(b,x) : op == 1 ? bag_erase(b,i) :
                   op == 2 ? bag_clear(b) : bag_peek(b,i,out+1);
        check_result(op+4,got,ok);
        CHECK(box.before == lo && box.after == hi);
        CHECK(b->data == data+1 && b->cap == capacity && b->len == n);
        CHECK(!memcmp(out,want,sizeof out) && !memcmp(data,expected,sizeof data));
        size_t observed[KEYS] = {0};
        for (size_t j=0; j<n; ++j) ++observed[key(data[j+1])];
        CHECK(!memcmp(counts,observed,sizeof counts));
    }
}

int main(void)
{
    const char *names[] = {"push_left","push_right","pop_left","pop_right",
                           "bag_insert","bag_erase","bag_clear","bag_peek"};
    for (size_t j=0; j<sizeof caps/sizeof caps[0]; ++j) {
        capacity = caps[j];
        test_dual();
        test_bag();
    }
    size_t total = 0, failed = 0;
    printf("{\"status\":\"pass\",\"seed\":%u,\"operations\":{", (unsigned)SEED);
    for (unsigned k=0; k<8; ++k) {
        CHECK(calls[k] > rejects[k] && (k == 6 ? !rejects[k] : rejects[k] > 0));
        total += calls[k];
        failed += rejects[k];
        printf("%s\"%s\":{\"calls\":%zu,\"false\":%zu}",k ? "," : "",names[k],calls[k],rejects[k]);
    }
    printf("},\"calls\":%zu,\"false\":%zu}\n",total,failed);
}
