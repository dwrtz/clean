/* Test driver and timed calls share one executable. Input generation,
   validation, warmup and printing are outside the timed interval. */
static unsigned state = 0x94126ac3u;
static unsigned random32(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static unsigned char *span(size_t n) {
    unsigned char *p = malloc(n ? n : 1);
    if (!p) abort();
    return p;
}

static size_t tests;
static void check(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    size_t expected = oracle(p,n,key,w);
    size_t actual = kernel(p,n,key,w);
    size_t other = scalar(p,n,key,w);
    if (actual != expected || other != expected) {
        fprintf(stderr, "case %zu, n=%zu w=%zu expected=%zu kernel=%zu scalar=%zu\n",
                tests,n,w,expected,actual,other);
        exit(1);
    }
    ++tests;
}

static void differential(void);
static size_t prepare(const char *name, unsigned char **buf, unsigned char *key, size_t *width);

int main(int argc, char **argv) {
    if (argc == 1) {
        differential();
        printf("%zu differential cases passed\n", tests);
        return 0;
    }
    if (argc != 3) return 2;
    state = (unsigned)strtoul(argv[2], NULL, 10);
    unsigned char *p, key[4] = {0};
    size_t w = 0;
    size_t n = prepare(argv[1], &p, key, &w);
    size_t expected = oracle(p,n,key,w);
    check(p,n,key,w);
    /* Volatile call target prevents hoisting repeated pure calls. */
    size_t (*volatile call)(const unsigned char *, size_t, const unsigned char *, size_t) = kernel;
    size_t rounds = 1 + 8388608 / (n + 64), sum = 0;
    uint64_t start = now();
    for (size_t j = 0; j < rounds; ++j) sum += call(p,n,key,w);
    uint64_t ns = now() - start;
    free(p);
    if (sum != rounds * expected || !ns) return 1;
    printf("%llu %zu\n", (unsigned long long)ns, sum);
    return 0;
}
