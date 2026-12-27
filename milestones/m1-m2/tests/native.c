/* Linux x86-64. Link the exact two candidate objects, without LTO.
   The program exits nonzero on any failure, including missing AVX2. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t sad_scalar(const uint8_t *, const uint8_t *, uint32_t);
extern uint64_t sad_avx2(const uint8_t *, const uint8_t *, uint32_t);

enum suite { EMPTY, PAIRS, IMPULSE, ALIGNMENT, OVERLAP, RANDOM, GUARD, WIDE, NSUITES };
static const char *const names[NSUITES] = {
    "empty", "one_byte", "lane_impulse", "alignment", "overlap",
    "random", "readonly_guard", "wide_sum"
};
static unsigned counts[NSUITES];
static uint32_t rng = UINT32_C(0x78c40fa3);
static uint32_t max_length;
static uint64_t max_sum;

static uint32_t draw(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

static void fill(uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        p[i] = (uint8_t)draw();
}

static void check(enum suite suite, const uint8_t *a, const uint8_t *b, uint32_t n)
{
    /* Independent identity with widened arithmetic. Never dereference an
       empty span, even when one or both pointers are null. */
    uint64_t want = 0;
    for (uint32_t i = 0; i < n; ++i) {
        uint64_t x = a[i], y = b[i];
        want += x + y - 2 * (x < y ? x : y);
    }
    const uint64_t scalar = sad_scalar(a, b, n);
    const uint64_t avx2 = sad_avx2(a, b, n);
    if (scalar != want || avx2 != want) {
        fprintf(stderr, "%s case %u, n=%" PRIu32 ": expected %" PRIu64
                ", scalar %" PRIu64 ", avx2 %" PRIu64 "\n",
                names[suite], counts[suite], n, want, scalar, avx2);
        exit(EXIT_FAILURE);
    }
    ++counts[suite];
    if (n > max_length) max_length = n;
    if (want > max_sum) max_sum = want;
}

static void short_cases(void)
{
    _Alignas(64) uint8_t a[640] = {0}, b[640] = {0};
    check(EMPTY, NULL, NULL, 0);
    check(EMPTY, NULL, b, 0);
    check(EMPTY, a, NULL, 0);
    check(EMPTY, a, b, 0);
    for (unsigned x = 0; x < 256; ++x) {
        for (unsigned y = 0; y < 256; ++y) {
            a[0] = (uint8_t)x;
            b[0] = (uint8_t)y;
            check(PAIRS, a, b, 1);
        }
    }
    a[0] = b[0] = 0;
    /* One nonzero distance per test across multiple vectors and the tail. */
    for (uint32_t k = 0; k < 97; ++k) {
        b[k] = 255;
        check(IMPULSE, a, b, 97);
        check(IMPULSE, b, a, 97);
        b[k] = 0;
    }
    fill(a, sizeof a);
    fill(b, sizeof b);
    const uint32_t lengths[] = {
        1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 95, 96, 97,
        127, 128, 129, 255, 256, 257, 511, 512, 513
    };
    for (size_t k = 0; k < sizeof lengths / sizeof *lengths; ++k) {
        for (unsigned x = 0; x < 64; ++x)
            for (unsigned y = 0; y < 64; ++y)
                check(ALIGNMENT, a + x, b + y, lengths[k]);
    }
    for (uint32_t n = 1; n <= 513; ++n) {
        check(OVERLAP, a, a, n);
        for (uint32_t shift = 1; shift <= 64 && shift < n; ++shift) {
            check(OVERLAP, a, a + shift, n);
            check(OVERLAP, a + shift, a, n);
        }
    }
    for (unsigned k = 0; k < 2048; ++k) {
        fill(a, sizeof a);
        fill(b, sizeof b);
        uint32_t n = 1 + draw() % 576;
        uint32_t x = draw() % 64;
        uint32_t y = draw() % 64;
        check(RANDOM, a + x, b + y, n);
    }
}

static void guarded(void)
{
    const long page = sysconf(_SC_PAGESIZE);
    if (page < 1024 || page > 1048576) {
        fputs("Unexpected system page size\n", stderr);
        exit(EXIT_FAILURE);
    }
    const size_t len = (size_t)page;
    /* [none][a][none][b][none] catches both overreads and underreads. */
    uint8_t *base = mmap(NULL, 5 * len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(EXIT_FAILURE); }
    uint8_t *a = base + len, *b = base + 3 * len;
    if (mprotect(a, len, PROT_READ | PROT_WRITE) ||
        mprotect(b, len, PROT_READ | PROT_WRITE)) {
        perror("mprotect writable"); exit(EXIT_FAILURE);
    }
    fill(a, len);
    fill(b, len);
    if (mprotect(a, len, PROT_READ) || mprotect(b, len, PROT_READ)) {
        perror("mprotect read-only"); exit(EXIT_FAILURE);
    }
    for (uint32_t n = 1; n <= 513; ++n) {
        check(GUARD, a + len - n, b + len - n, n);
        check(GUARD, a, b + len - n, n);
        check(GUARD, a + len - n, b, n);
        check(GUARD, a, b, n);
    }
    check(GUARD, a, b, (uint32_t)len);
    if (munmap(base, 5 * len)) { perror("munmap"); exit(EXIT_FAILURE); }
}

static void large_cases(void)
{
    const uint32_t wide = UINT32_MAX / 255u + 1u;
    uint8_t *a = malloc(wide), *b = malloc(wide);
    if (!a || !b) { perror("malloc"); exit(EXIT_FAILURE); }
    fill(a, 1114112);
    fill(b, 1114112);
    for (uint32_t n = 1024; n <= 1048576; n *= 2) {
        check(RANDOM, a, b, n - 1);
        check(RANDOM, a, b, n);
        check(RANDOM, a, b, n + 1);
    }
    for (unsigned k = 0; k < 128; ++k) {
        uint32_t x = draw() % 65536;
        uint32_t y = draw() % 65536;
        uint32_t n = 1 + draw() % 1048576;
        check(RANDOM, a + x, b + y, n);
    }
    memset(a, 0, wide);
    memset(b, 255, wide);
    check(WIDE, a, b, wide - 1); /* equals UINT32_MAX */
    check(WIDE, a, b, wide);     /* exceeds UINT32_MAX */
    check(WIDE, b, a, wide);
    free(a);
    free(b);
}

int main(void)
{
    if (!__builtin_cpu_supports("avx2")) {
        fputs("OS-enabled AVX2 is required\n", stderr);
        return 77;
    }
    short_cases();
    guarded();
    large_cases();
    unsigned total = 0;
    for (int k = 0; k < NSUITES; ++k) total += counts[k];
    printf("{\"status\":\"pass\",\"cases_per_kernel\":%u,\"calls\":%u,"
           "\"max_length\":%" PRIu32 ",\"max_sum\":%" PRIu64 ",\"suites\":{",
           total, 2 * total, max_length, max_sum);
    for (int k = 0; k < NSUITES; ++k)
        printf("%s\"%s\":%u", k ? "," : "", names[k], counts[k]);
    puts("}}");
    return 0;
}
