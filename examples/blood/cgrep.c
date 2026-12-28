/* Single-threaded byte-oriented line search for regular files.
   Each fast pattern consists of one or two fixed-width pieces. A literal
   can be followed by decimal classes with fixed repetitions, or a two-digit
   alternation. The only variable part is a single .* between pieces.
   Other command lines are delegated to rg unless --strict-fast is present. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include "Search/checked.c"
#include "tree.h"

enum { MAX_DIGITS = 16, PREFETCH = 4096 };
enum form { LITERAL, CLASSES, PAIRS, SERVICE, MS };
struct piece {
    const char *text;
    size_t literal, width;
    enum form form;
    unsigned digits[MAX_DIGITS];
    unsigned pairs[10];
};

static int digit(char c) { return c >= '0' && c <= '9'; }

/* A digit or decimal class denotes a ten-bit set. */
static unsigned digit_set(const char **next, const char *end) {
    const char *p = *next;
    if (p == end) return 0;
    unsigned bits = 0;
    if (digit(*p)) {
        bits = 1u << (*p++ - '0');
    } else {
        if (*p++ != '[') return 0;
        while (p < end && digit(*p)) {
            unsigned lo = (unsigned)(*p++ - '0'), hi = lo;
            if (p < end && *p == '-') {
                if (++p == end || !digit(*p)) return 0;
                hi = (unsigned)(*p++ - '0');
                if (hi < lo) return 0;
            }
            for (unsigned i = lo; i <= hi; ++i) bits |= 1u << i;
        }
        if (!bits || p == end || *p++ != ']') return 0;
    }
    *next = p;
    return bits;
}

/* Compile each two-digit alternative into a row of allowed low digits.
   Select the checked 00..15 predicate by set equality, independent of
   branch order, duplication or how the character classes were written. */
static int pairs(struct piece *out, const char *p, const char *end) {
    if (end - p >= 2 && p[0] == '?' && p[1] == ':') p += 2;
    for (;;) {
        unsigned high = digit_set(&p, end);
        unsigned low = digit_set(&p, end);
        if (!high || !low || p == end) return 0;
        out->digits[0] |= high;
        for (unsigned d = 0; d < 10; ++d)
            if (high & (1u << d)) out->pairs[d] |= low;
        if (*p == ')') break;
        if (*p++ != '|') return 0;
    }
    if (p + 1 != end) return 0;
    out->width += 2;
    out->form = out->digits[0] == 3 && out->pairs[0] == 0x3ff && out->pairs[1] == 0x3f
        ? SERVICE : PAIRS;
    return 1;
}

static int classes(struct piece *out, const char *p, const char *end) {
    unsigned count = 0;
    while (p < end) {
        unsigned bits = digit_set(&p, end);
        if (!bits) return 0;
        unsigned repeat = 1;
        if (p < end && *p == '{') {
            ++p;
            repeat = 0;
            while (p < end && digit(*p)) {
                repeat = 10 * repeat + (unsigned)(*p++ - '0');
                if (repeat > MAX_DIGITS) return 0;
            }
            if (!repeat || p == end || *p++ != '}') return 0;
        }
        if (repeat > MAX_DIGITS - count) return 0;
        while (repeat--) out->digits[count++] = bits;
    }
    out->width = out->literal + count;
    out->form = count == 3 && out->digits[0] == 0x300 && out->digits[1] == 0x3ff &&
                out->digits[2] == 0x3ff ? MS : CLASSES;
    return 1;
}

static int parse(struct piece *out, const char *s, const char *end, int fixed) {
    const char *p = s;
    while (p < end && (fixed || !strchr("\\.^$*+?{}[]()|", *p))) {
        if (*p == '\n' || (unsigned char)*p > 127) return 0;
        ++p;
    }
    if (p == s) return 0;
    out->text = s;
    out->literal = out->width = (size_t)(p - s);
    if (p == end) return 1;
    if (*p == '(') return pairs(out, p + 1, end);
    return classes(out, p, end);
}

static inline int matches(const struct piece *pat, const unsigned char *p) {
    if (memcmp(p, pat->text, pat->literal)) return 0;
    p += pat->literal;
    if (pat->form == MS) return (int)cl_ms(p[0], p[1], p[2]);
    if (pat->form == SERVICE) return (int)cl_service(p[0], p[1]);
    if (pat->form == PAIRS) {
        unsigned a = p[0] - (unsigned)'0', b = p[1] - (unsigned)'0';
        return a < 10 && b < 10 && (pat->pairs[a] & (1u << b));
    }
    for (size_t i = 0; i < pat->width - pat->literal; ++i) {
        unsigned d = p[i] - (unsigned)'0';
        if (d > 9 || !(pat->digits[i] & (1u << d))) return 0;
    }
    return 1;
}

/* A prefix must end at or before stop. Never search a failed starting
   position again, even on very long lines with many suffix candidates. */
static int contains(const struct piece *pat, const unsigned char *p, const unsigned char *stop) {
    __m256i first = _mm256_set1_epi8(pat->text[0]);
    size_t offset = pat->literal - 1;
    __m256i last = _mm256_set1_epi8(pat->text[offset]);
    while ((size_t)(stop - p) >= pat->width + 31) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)p);
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(p + offset));
        uint32_t mask = (uint32_t)_mm256_movemask_epi8(_mm256_and_si256(
            _mm256_cmpeq_epi8(first, a), _mm256_cmpeq_epi8(last, b)));
        while (mask) {
            if (matches(pat, p + __builtin_ctz(mask))) return 1;
            mask &= mask - 1;
        }
        p += 32;
    }
    while ((size_t)(stop - p) >= pat->width) {
        p = memchr(p, pat->text[0], (size_t)(stop - p) - pat->width + 1);
        if (!p) return 0;
        if (matches(pat, p)) return 1;
        ++p;
    }
    return 0;
}

struct search {
    struct piece left, right;
    const unsigned char *end, *line, *seen, *unchecked;
    int count_only, forward;
    size_t found;
};

static void fail(const char *name) {
    perror(name);
    exit(2);
}

static void candidate(struct search *s, const unsigned char *p) {
    if (p < s->seen) return;
    if (s->forward) {
        if (!matches(&s->left, p)) return;
        /* The earliest complete left piece leaves the largest suffix to
           search. Repeating this for later left matches cannot add a hit. */
        const unsigned char *after = p + s->left.width;
        const unsigned char *nl = memchr(after, '\n', (size_t)(s->end - after));
        s->found += contains(&s->right, after, nl ? nl : s->end);
        s->seen = nl ? nl + 1 : s->end;
        return;
    }
    if (!matches(&s->right, p)) return;
    if (s->left.width || !s->count_only) {
        const unsigned char *nl = memrchr(s->seen, '\n', (size_t)(p - s->seen));
        if (nl) s->line = s->unchecked = nl + 1;
        if (s->left.width && !contains(&s->left, s->unchecked, p)) {
            s->seen = p;
            if ((size_t)(p - s->unchecked) >= s->left.width)
                s->unchecked = p - s->left.width + 1;
            return;
        }
    }
    ++s->found;
    const unsigned char *after = p + s->right.width;
    const unsigned char *nl = memchr(after, '\n', (size_t)(s->end - after));
    const unsigned char *next = nl ? nl + 1 : s->end;
    if (!s->count_only) {
        size_t bytes = (size_t)(next - s->line);
        if (fwrite_unlocked(s->line, 1, bytes, stdout) != bytes ||
            (!nl && putchar_unlocked('\n') == EOF)) fail("stdout");
    }
    s->seen = s->line = s->unchecked = next;
}

/* Filter starts in parallel with the first literal byte and a second
   byte. When the first digit class is a pair differing by just one bit,
   OR that bit into the input and test the pair with one comparison. */
struct filter {
    __m256i first, other, fold;
    size_t offset;
};
static struct filter compile(const struct piece *pat) {
    size_t offset = pat->literal - 1;
    unsigned other = (unsigned char)pat->text[offset], fold = 0;
    unsigned set = pat->digits[0];
    if (__builtin_popcount(set) == 2) {
        unsigned a = '0' + (unsigned)__builtin_ctz(set);
        unsigned b = '0' + (unsigned)__builtin_ctz(set & (set - 1));
        if (__builtin_popcount(a ^ b) == 1) {
            other = a | b;
            fold = a ^ b;
            offset = pat->literal;
        }
    }
    return (struct filter){_mm256_set1_epi8(pat->text[0]), _mm256_set1_epi8((char)other),
        _mm256_set1_epi8((char)fold), offset};
}

static inline uint32_t starts(const struct filter *f, const unsigned char *p) {
    __m256i a = _mm256_loadu_si256((const __m256i_u *)p);
    __m256i b = _mm256_loadu_si256((const __m256i_u *)(p + f->offset));
    __m256i hits = _mm256_and_si256(_mm256_cmpeq_epi8(a, f->first),
        _mm256_cmpeq_epi8(_mm256_or_si256(b, f->fold), f->other));
    return (uint32_t)_mm256_movemask_epi8(hits);
}

/* For a short literal, compute every exact match and LF bit before
   consuming lines. Within a line's bit range, subtracting its match bits
   from its terminating LF clears that LF iff the line has a match. Any
   borrow out of the word is precisely an unfinished matching line. */
static inline unsigned literal_mask(const struct piece *pat, const unsigned char *p,
                                    unsigned *lf) {
    __m256i x = _mm256_loadu_si256((const __m256i_u *)p);
    *lf = (unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8('\n')));
    __m256i m = _mm256_cmpeq_epi8(x, _mm256_set1_epi8(pat->text[0]));
    for (size_t i = 1; i < pat->width; ++i) {
        x = _mm256_loadu_si256((const __m256i_u *)(p + i));
        m = _mm256_and_si256(m, _mm256_cmpeq_epi8(x, _mm256_set1_epi8(pat->text[i])));
    }
    return (unsigned)_mm256_movemask_epi8(m);
}

static inline void count_short(struct search *s, const unsigned char *p, size_t left) {
    unsigned char carry = 0;
    size_t total = 0;
    while (left >= 64) {
        if (left > PREFETCH) __builtin_prefetch(p + PREFETCH, 0, 3);
        unsigned lo, hi;
        uint64_t hits = literal_mask(&s->right, p, &lo);
        hits |= (uint64_t)literal_mask(&s->right, p + 32, &hi) << 32;
        uint64_t nl = lo | ((uint64_t)hi << 32);
        unsigned long long diff;
        carry = _subborrow_u64(carry, nl, hits, &diff);
        total += __builtin_popcountll(nl & ~diff);
        p += 64;
        left -= 64;
    }
    s->found += total;
    if (carry) {
        ++s->found;
        const unsigned char *nl = memchr(p, '\n', (size_t)(s->end - p));
        if (!nl) return;
        s->seen = nl + 1;
    }
    for (size_t i = 0; i < left; ++i) candidate(s, p + i);
}

static inline uint64_t probes(const struct filter *f, const unsigned char *p) {
    return starts(f, p) | ((uint64_t)starts(f, p + 32) << 32);
}

static inline void visit(struct search *s, const unsigned char *p, uint64_t hits) {
    while (hits) {
        candidate(s, p + __builtin_ctzll(hits));
        hits &= hits - 1;
    }
}

/* On two-piece counts, sample at most 64 KiB of legal starts for both
   filters. A clear difference in probe density pays for a forward scan.
   The sample selects a plan only. The scan always starts at byte zero. */
static int prefer_left(const struct search *s, const unsigned char *p, size_t length) {
    size_t max = s->left.width > s->right.width ? s->left.width : s->right.width;
    size_t n = length - max + 1;
    if (n > 65536) n = 65536;
    const struct filter a = compile(&s->left), b = compile(&s->right);
    unsigned first = 0, last = 0;
    for (size_t i = 0; i + 64 <= n; i += 64) {
        first += __builtin_popcountll(probes(&a, p+i));
        last += __builtin_popcountll(probes(&b, p+i));
    }
    return last > 2 * first + 4;
}

static void scan(struct search *s, const unsigned char *p, size_t length) {
    if (length < s->right.width || length - s->right.width < s->left.width) return;
    s->forward = s->count_only && s->left.width && prefer_left(s, p, length);
    const struct piece *probe = s->forward ? &s->left : &s->right;
    size_t width = probe->width;
    s->end = p + length;
    s->line = s->seen = s->unchecked = p;
    const struct filter f = compile(probe);
    /* Number of legal starts, so even the last shifted vector is in range. */
    size_t left = length - width + 1;
    if (s->count_only && !s->left.width && s->right.form == LITERAL && width <= 4) {
        count_short(s, p, left);
        return;
    }
    /* Two independent masks hide load latency. Issue prefetches only
       while both addresses are themselves legal starts in the mapping. */
    while (left >= PREFETCH + 128) {
        __builtin_prefetch(p + PREFETCH, 0, 3);
        __builtin_prefetch(p + PREFETCH + 64, 0, 3);
        uint64_t a = probes(&f, p);
        uint64_t b = probes(&f, p + 64);
        visit(s, p, a);
        visit(s, p + 64, b);
        p += 128;
        left -= 128;
    }
    while (left >= 64) {
        visit(s, p, probes(&f, p));
        p += 64;
        left -= 64;
    }
    for (size_t i = 0; i < left; ++i) candidate(s, p + i);
}

static int fallback(int strict, char **argv) {
    if (strict) {
        fputs("cgrep: outside fast profile (one regular text file and a supported pattern required)\n", stderr);
        return 2;
    }
    argv[0] = "rg";
    execvp("rg", argv);
    fail("rg");
    return 2;
}

int main(int argc, char **argv) {
    struct search s = {0};
    int fixed = 0, strict = 0, other = 0, i = 1;
    for (int j = 1; j < argc && argv[j][0] == '-' && strcmp(argv[j], "--"); ++j) {
        if (!strcmp(argv[j], "--strict-fast")) {
            strict = 1;
            memmove(argv + j, argv + j + 1, (size_t)(argc - j) * sizeof *argv);
            --argc;
            --j;
        } else if (!strcmp(argv[j], "-j") && j + 1 < argc) ++j;
    }
    int handled = tree_search(argc, argv);
    if (handled >= 0) return handled;
    for (; i < argc && argv[i][0] == '-'; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "-c") || !strcmp(arg, "--count")) s.count_only = 1;
        else if (!strcmp(arg, "-F") || !strcmp(arg, "--fixed-strings")) fixed = 1;
        else if (!strcmp(arg, "-j1") || !strcmp(arg, "-a") || !strcmp(arg, "--text")) continue;
        else if (!strcmp(arg, "-j") && i + 1 < argc && !strcmp(argv[i+1], "1")) ++i;
        else if (!strcmp(arg, "--")) { ++i; break; }
        else other = 1;
    }
    if (other || argc - i != 2 || argv[i+1][0] == '-')
        return fallback(strict, argv);
    const char *pat = argv[i], *end = pat + strlen(pat), *path = argv[i+1];
    const char *gap = fixed ? NULL : strstr(pat, ".*");
    if ((gap && !parse(&s.left, pat, gap, 0)) ||
        !parse(&s.right, gap ? gap + 2 : pat, end, fixed))
        return fallback(strict, argv);
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) fail(path);
    struct stat st;
    if (fstat(fd, &st)) fail(path);
    if (!S_ISREG(st.st_mode) || st.st_size < 0 || (uintmax_t)st.st_size > PTRDIFF_MAX) {
        close(fd);
        return fallback(strict, argv);
    }
    if (st.st_size) {
        size_t length = (size_t)st.st_size;
        unsigned char *base = mmap(NULL, length, PROT_READ, MAP_PRIVATE, fd, 0);
        if (base == MAP_FAILED) fail(path);
        static char buffer[128 * 1024];
        setvbuf(stdout, buffer, _IOFBF, sizeof buffer);
        scan(&s, base, length);
        if (munmap(base, length)) fail(path);
    }
    if (close(fd)) fail(path);
    if (s.count_only && s.found && printf("%zu\n", s.found) < 0) fail("stdout");
    if (fflush(stdout) || ferror(stdout)) fail("stdout");
    return s.found ? 0 : 1;
}
