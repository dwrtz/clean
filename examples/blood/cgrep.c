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

#ifndef CGREP_PLAN
#define CGREP_PLAN 0
#endif
#if CGREP_PLAN < 0 || CGREP_PLAN > 3
#error Invalid CGREP_PLAN
#endif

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

/* Form one exact bit per legal start. The optional decimal path is
   only for pieces admitted by simple_piece below. */
static inline unsigned piece_mask(const struct piece *pat, const unsigned char *p,
                                    unsigned *lf, int digits) {
    __m256i x = _mm256_loadu_si256((const __m256i_u *)p);
    *lf = (unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8('\n')));
    __m256i m = _mm256_cmpeq_epi8(x, _mm256_set1_epi8(pat->text[0]));
    for (size_t i = 1; i < (digits ? pat->literal : pat->width); ++i) {
        x = _mm256_loadu_si256((const __m256i_u *)(p + i));
        m = _mm256_and_si256(m, _mm256_cmpeq_epi8(x, _mm256_set1_epi8(pat->text[i])));
    }
    /* Adding 80 maps ASCII 0 through 9 to signed bytes -128 through -119. */
    for (size_t i = pat->literal; digits && i < pat->width; ++i) {
        x = _mm256_loadu_si256((const __m256i_u *)(p + i));
        x = _mm256_add_epi8(x, _mm256_set1_epi8(80));
        m = _mm256_and_si256(m, _mm256_cmpgt_epi8(_mm256_set1_epi8(-118), x));
    }
    return (unsigned)_mm256_movemask_epi8(m);
}

static inline uint64_t block_mask(const struct piece *pat, const unsigned char *p,
                                  uint64_t *lines, int digits) {
    unsigned lo, hi;
    uint64_t hits = piece_mask(pat, p, &lo, digits);
    hits |= (uint64_t)piece_mask(pat, p + 32, &hi, digits) << 32;
    *lines = lo | ((uint64_t)hi << 32);
    return hits;
}

__attribute__((target("avx512f,avx512bw")))
static inline uint64_t wide_mask(const struct piece *pat, const unsigned char *p, uint64_t *lf);

/* Subtracting hits from LF clears exactly one LF per matching line.
   A borrow out is an unfinished matching line. */
__attribute__((always_inline))
static inline void count_short(struct search *s, const unsigned char *p, size_t left, int wide) {
    unsigned char carry = 0;
    size_t total = 0;
    while (left >= 64) {
        if (left > PREFETCH) __builtin_prefetch(p + PREFETCH, 0, 3);
        uint64_t nl;
        uint64_t hits = wide ? wide_mask(&s->right, p, &nl) : block_mask(&s->right, p, &nl, 0);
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

/* Compare the default two-byte probe with other mandatory literal
   positions. Every candidate is necessary even when the sample differs
   from later data. Keep the checked folded digit probe unchanged. */
static unsigned rank_filter(const struct filter *f, const unsigned char *p) {
    unsigned hits = 0;
    for (size_t i = 0; i < 16384; i += 64)
        hits += __builtin_popcountll(probes(f, p + i));
    return hits;
}

static struct filter select_filter(const struct piece *pat, const unsigned char *p, size_t n) {
    struct filter best = compile(pat);
    if (CGREP_PLAN < 2 || pat->literal < 3 || n < 16384 || best.offset == pat->literal)
        return best;
    unsigned score = rank_filter(&best, p);
    size_t positions[] = {pat->literal / 2, 1, pat->literal - 2};
    for (unsigned i = 0; i < 3 && score > 4; ++i) {
        struct filter f = best;
        f.offset = positions[i];
        f.other = _mm256_set1_epi8(pat->text[f.offset]);
        unsigned count = rank_filter(&f, p);
        if (count < score) {
            score = count;
            best = f;
        }
    }
    return best;
}

static int simple_piece(const struct piece *pat) {
    if (pat->width > 8) return 0;
    if (pat->form == LITERAL) return 1;
    if (pat->form != CLASSES) return 0;
    for (size_t i = 0; i < pat->width - pat->literal; ++i)
        if (pat->digits[i] != 0x3ff) return 0;
    return 1;
}

/* Use the same 64 legal starts as block_mask, with one AVX-512BW
   comparison per byte in the pattern. No native v4 requirement. */
__attribute__((target("avx512f,avx512bw")))
static inline uint64_t wide_mask(const struct piece *pat, const unsigned char *p, uint64_t *lf) {
    __m512i x = _mm512_loadu_si512(p);
    *lf = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('\n'));
    uint64_t mask = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(pat->text[0]));
    for (size_t i = 1; i < pat->literal; ++i)
        mask &= _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p + i), _mm512_set1_epi8(pat->text[i]));
    for (size_t i = pat->literal; i < pat->width; ++i) {
        x = _mm512_add_epi8(_mm512_loadu_si512(p + i), _mm512_set1_epi8(80));
        mask &= _mm512_cmplt_epi8_mask(x, _mm512_set1_epi8(-118));
    }
    return mask;
}

__attribute__((target("avx512f,avx512bw")))
static void count_short_wide(struct search *s, const unsigned char *p, size_t left) {
    count_short(s, p, left, 1);
}

/* Align the last byte of each left piece with the first byte of each
   right piece and its line feed. Subtraction produces the incoming
   borrow at each lane by XOR with the two masks. This bit says a left
   piece already ended strictly before this position on the same line.
   Count only right starts at these positions using the same LF trick. */
__attribute__((always_inline))
static inline size_t count_pair(const struct search *s, const unsigned char *p, size_t length, int wide) {
    const size_t shift = s->left.width - 1;
    size_t left = length - shift - s->right.width + 1;
    unsigned char ready = 0, found = 0;
    size_t total = 0;
    while (left >= 64) {
        if (left > PREFETCH) __builtin_prefetch(p + PREFETCH, 0, 3);
        const unsigned char *q = p + shift;
        uint64_t lines, unused;
        uint64_t ends = wide ? wide_mask(&s->left, p, &unused) : block_mask(&s->left, p, &unused, 1);
        uint64_t hits = wide ? wide_mask(&s->right, q, &lines) : block_mask(&s->right, q, &lines, 1);
        unsigned long long diff;
        ready = _subborrow_u64(ready, lines, ends, &diff);
        hits &= lines ^ ends ^ diff;
        found = _subborrow_u64(found, lines, hits, &diff);
        total += __builtin_popcountll(lines & ~diff);
        p += 64;
        left -= 64;
    }
    for (; left; --left, ++p) {
        const unsigned char *q = p + shift;
        if (*q == '\n') {
            total += found;
            ready = found = 0;
        } else {
            if (ready && matches(&s->right, q)) found = 1;
            if (matches(&s->left, p)) ready = 1;
        }
    }
    return total + found;
}

__attribute__((target("avx512f,avx512bw")))
static size_t count_pair_wide(const struct search *s, const unsigned char *p, size_t length) {
    return count_pair(s, p, length, 1);
}

enum direction { RIGHT_FIRST, LEFT_FIRST, DENSE_PAIR };

/* On two-piece counts, sample at most 64 KiB of legal starts for both
   filters. A clear difference in probe density pays for a forward scan.
   The sample selects a plan only. The scan always starts at byte zero. */
static enum direction choose_scan(const struct search *s, const unsigned char *p, size_t length) {
    size_t max = s->left.width > s->right.width ? s->left.width : s->right.width;
    size_t n = length - max + 1;
    if (n > 65536) n = 65536;
    const struct filter a = compile(&s->left), b = compile(&s->right);
    unsigned first = 0, last = 0;
    for (size_t i = 0; i + 64 <= n; i += 64) {
        first += __builtin_popcountll(probes(&a, p+i));
        last += __builtin_popcountll(probes(&b, p+i));
    }
    /* Group two frequent probes in one pass. For a rare side the cost
       of producing both exact masks is higher than checking a few hits. */
    if (CGREP_PLAN == 3 && simple_piece(&s->left) && simple_piece(&s->right) &&
        first >= 240 && last >= 240 && last <= 2 * first) return DENSE_PAIR;
    return last > 2 * first + 4 ? LEFT_FIRST : RIGHT_FIRST;
}

/* Equal first and last words cover the whole literal when their
   lengths add to at least the width. memcpy permits unaligned inputs. */
static inline int equal_literal(const char *key, const unsigned char *p, size_t n) {
    if (n >= 8 && n <= 16) {
        uint64_t a, b, c, d;
        memcpy(&a, key, 8); memcpy(&b, p, 8);
        memcpy(&c, key + n - 8, 8); memcpy(&d, p + n - 8, 8);
        return !((a ^ b) | (c ^ d));
    }
    if (n >= 4 && n < 8) {
        uint32_t a, b, c, d;
        memcpy(&a, key, 4); memcpy(&b, p, 4);
        memcpy(&c, key + n - 4, 4); memcpy(&d, p + n - 4, 4);
        return !((a ^ b) | (c ^ d));
    }
    return !memcmp(key, p, n);
}

/* Count a single literal per matching line. The caller supplies only
   legal starts, including room for both overlapping words. */
static inline void literal_hits(struct search *s, const unsigned char *p,
                                uint64_t hits, size_t width) {
    const char *key = s->right.text;
    while (hits) {
        const unsigned char *q = p + __builtin_ctzll(hits);
        hits &= hits-1;
        if (q < s->seen || !equal_literal(key, q, width)) continue;
        const unsigned char *after = q + width;
        const unsigned char *lf = memchr(after, '\n', (size_t)(s->end - after));
        ++s->found;
        s->seen = lf ? lf + 1 : s->end;
    }
}

/* Interleave independent regions on ONE CPU. Prefetch two 256-byte
   groups ahead in each region to overlap unrelated cache misses.
   Cut only after LF. A missing cut declines the plan before scanning.
   Each probe is a literal, so its second byte needs no digit folding. */
__attribute__((target("avx512f,avx512bw")))
static int interleave(struct search *s, const unsigned char *base, size_t n,
                      const struct filter *f, size_t width) {
    enum { REGIONS = 16, GROUP = 256, AHEAD = 512 };
    const unsigned char *begin[REGIONS], *start = base;
    struct search part[REGIONS];
    unsigned char carry[REGIONS] = {0};
    size_t common = n;
    for (unsigned j = 0; j < REGIONS; ++j) {
        const unsigned char *end = base + n;
        if (j + 1 < REGIONS) {
            const unsigned char *lf = memchr(base + (j+1)*(n/REGIONS), '\n', 4096);
            if (!lf) return 0;
            end = lf + 1;
        }
        size_t len = (size_t)(end - start);
        if (len < width) return 0;
        size_t legal = len - width + 1;
        if (legal < common) common = legal;
        part[j] = *s;
        part[j].found = 0;
        begin[j] = part[j].seen = part[j].line = part[j].unchecked = start;
        part[j].end = end;
        start = end;
    }

    const __m512i a = _mm512_broadcast_i64x4(f->first);
    const __m512i b = _mm512_broadcast_i64x4(f->other);
    const int triple = !s->left.width && width == 3;
    size_t i = 0;
    for (; i + GROUP <= common; i += GROUP) {
        for (unsigned j = 0; j < REGIONS; ++j) {
            const unsigned char *p = begin[j] + i;
#pragma GCC unroll 4
            for (unsigned k = 0; k < GROUP; k += 64) {
                if (i + GROUP + AHEAD <= common) __builtin_prefetch(p + k + AHEAD);
                if (triple) {
                    /* Exact three-byte starts. A pending match belongs to
                       this region even across a rotation of the scan. */
                    __m512i x = _mm512_loadu_si512(p+k);
                    uint64_t nl = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('\n'));
                    uint64_t hits = _mm512_cmpeq_epi8_mask(x, a);
                    for (unsigned d = 1; d < 3; ++d)
                        hits &= _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p+k+d),
                                                      _mm512_set1_epi8(s->right.text[d]));
                    unsigned long long diff;
                    carry[j] = _subborrow_u64(carry[j], nl, hits, &diff);
                    part[j].found += __builtin_popcountll(nl & ~diff);
                } else {
                    uint64_t hits = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p+k), a);
                    hits &= _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p+k+f->offset), b);
                    if (hits) {
                        if (s->forward) visit(&part[j], p+k, hits);
                        else literal_hits(&part[j], p+k, hits, width);
                    }
                }
            }
        }
    }
    /* Different cut positions leave different numbers of legal starts. */
    for (unsigned j = 0; j < REGIONS; ++j) {
        struct search *t = part + j;
        const unsigned char *p = begin[j] + i;
        size_t left = (size_t)(t->end - p) + 1 - width;
        if (carry[j]) {
            ++t->found;
            const unsigned char *nl = memchr(p, '\n', (size_t)(t->end - p));
            t->seen = nl ? nl + 1 : t->end;
        }
        while (left >= 64) {
            visit(t, p, probes(f, p));
            left -= 64;
            p += 64;
        }
        for (size_t k = 0; k < left; ++k) candidate(t, p + k);
        s->found += t->found;
    }
    return 1;
}

/* A filter consists solely of necessary byte comparisons. Use the
   sample to select it once, even when we count separate input tiles. */
struct plan {
    enum direction direction;
    struct filter filter;
};

static void prepare(struct plan *plan, const struct search *s, const unsigned char *p, size_t n) {
    plan->direction = s->count_only && s->left.width ? choose_scan(s, p, n) : RIGHT_FIRST;
    const struct piece *probe = plan->direction == LEFT_FIRST ? &s->left : &s->right;
    if (plan->direction != DENSE_PAIR)
        plan->filter = select_filter(probe, p, n - probe->width + 1);
}

static void scan_range(struct search *s, const unsigned char *p, size_t length, const struct plan *cached) {
    if (length < s->right.width || length - s->right.width < s->left.width) return;
    enum direction plan = cached ? cached->direction :
        (s->count_only && s->left.width ? choose_scan(s, p, length) : RIGHT_FIRST);
    if (plan == DENSE_PAIR) {
        s->found += __builtin_cpu_supports("avx512bw") ? count_pair_wide(s, p, length)
            : count_pair(s, p, length, 0);
        return;
    }
    s->forward = plan == LEFT_FIRST;
    const struct piece *probe = s->forward ? &s->left : &s->right;
    size_t width = probe->width;
    s->end = p + length;
    s->line = s->seen = s->unchecked = p;
    /* Number of legal starts, so even the last shifted vector is in range. */
    size_t left = length - width + 1;
    if (CGREP_PLAN == 3 && s->count_only && (!s->left.width || s->forward) &&
        probe->form == LITERAL && (width == 3 || width >= 5) && width <= 64 &&
        length >= 8*1024*1024 && __builtin_cpu_supports("avx512bw")) {
        const struct filter f = cached ? cached->filter : select_filter(probe, p, left);
        if (interleave(s, p, length, &f, width)) return;
    }
    if (s->count_only && !s->left.width && s->right.form == LITERAL && width <= 4) {
        if (__builtin_cpu_supports("avx512bw")) count_short_wide(s, p, left);
        else count_short(s, p, left, 0);
        return;
    }
    const struct filter f = cached ? cached->filter : select_filter(probe, p, left);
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

static void scan(struct search *s, const unsigned char *p, size_t n) {
    scan_range(s, p, n, NULL);
}

/* A raw count has no per-line output to order. Divide the mapping at
   complete line boundaries. A missing LF near a proposed split simply
   combines adjacent regions. No source byte belongs to two scans. */
enum { COUNT_WORKERS=5, COUNT_SPANS=COUNT_WORKERS*6 };
struct count_group {
    const struct search *query;
    const unsigned char *cut[COUNT_SPANS+1];
    unsigned spans;
    atomic_uint next;
};
struct count_job {
    struct count_group *group;
    size_t matches;
};

static void *count_run(void *arg) {
    struct count_job *job=arg;
    struct count_group *g=job->group;
    size_t total=0;
    for (;;) {
        unsigned i=atomic_fetch_add_explicit(&g->next,1,memory_order_relaxed);
        if (i>=g->spans) break;
        struct search q=*g->query;
        scan(&q,g->cut[i],(size_t)(g->cut[i+1]-g->cut[i]));
        total+=q.found;
    }
    job->matches=total;
    return NULL;
}

static void file_search(struct search *s,const unsigned char *base,size_t n,int single) {
    cpu_set_t cpus;
    if (single || !s->count_only || n < 8*1024*1024 ||
        sched_getaffinity(0,sizeof cpus,&cpus) || CPU_COUNT(&cpus)<2) {
        scan(s,base,n);
        return;
    }
    unsigned jobs=CPU_COUNT(&cpus);
    if (jobs>COUNT_WORKERS) jobs=COUNT_WORKERS;
    struct count_group g={.query=s,.cut={base}};
    size_t parts=n/(1024*1024);
    if (parts>COUNT_SPANS) parts=COUNT_SPANS;
    size_t step=n/parts;
    for (unsigned i=1;i<parts;++i) {
        const unsigned char *lf=memchr(base+i*step,'\n',4096);
        if (lf) g.cut[++g.spans]=lf+1;
    }
    g.cut[++g.spans]=base+n;
    if (jobs>g.spans) jobs=g.spans;
    struct count_job work[COUNT_WORKERS];
    pthread_t threads[COUNT_WORKERS];
    unsigned active=1;
    while (active<jobs) {
        work[active].group=&g;
        if (pthread_create(&threads[active],NULL,count_run,work+active)) break;
        ++active;
    }
    work[0].group=&g;
    count_run(work);
    for (unsigned i=1;i<active;++i) {
        int rc=pthread_join(threads[i],NULL);
        if (rc) { errno=rc; fail("join"); }
    }
    for (unsigned i=0;i<active;++i) s->found+=work[i].matches;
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

#include "index.h"

static unsigned char *map_input(int fd, size_t length, const char *path) {
    int flags = MAP_PRIVATE;
    if (CGREP_PLAN >= 1 && length <= 128 * 1024 * 1024) flags |= MAP_POPULATE;
    unsigned char *base = mmap(NULL, length, PROT_READ, flags, fd, 0);
    if (base == MAP_FAILED) fail(path);
    return base;
}

static int expression(struct search *s, const char *pat, int fixed) {
    const char *end = pat + strlen(pat);
    const char *gap = fixed ? NULL : strstr(pat, ".*");
    return (!gap || parse(&s->left, pat, gap, 0)) &&
        parse(&s->right, gap ? gap + 2 : pat, end, fixed);
}

/* The query set is known at launch. Keep the current tile hot for the
   next query. Only split after LF so that the additive line-count
   invariant holds independently for every pattern, including overlaps. */
static void grouped(struct search *queries, size_t count, const unsigned char *p, size_t n) {
    enum { TILE = 256 * 1024 };
    if (count > SIZE_MAX / sizeof(struct plan)) { errno = EOVERFLOW; fail("plans"); }
    struct plan *plans = aligned_alloc(_Alignof(struct plan), count * sizeof *plans);
    if (!plans) fail("aligned_alloc");
    for (size_t i = 0; i < count; ++i) {
        const struct search *s = queries + i;
        if (n >= s->right.width && n - s->right.width >= s->left.width)
            prepare(plans+i, s, p, n);
    }
    while (n) {
        size_t take = n;
        if (n > TILE) {
            const unsigned char *lf = memchr(p + TILE, '\n', n - TILE);
            if (lf) take = (size_t)(lf - p) + 1;
        }
        for (size_t i = 0; i < count; ++i) scan_range(queries+i, p, take, plans+i);
        p += take;
        n -= take;
    }
    free(plans);
}

/* One exact count per argument, including zero. This mode always
   uses one worker and refuses unsupported input before emitting output. */
static int counts(int argc, char **argv) {
    int first = argc > 1 && !strcmp(argv[1], "-j1") ? 2 : 1;
    if (argc < first + 3 || strcmp(argv[argc-2], "--")) {
        fputs("usage: cgrep --counts [-j1] PATTERN ... -- FILE\n", stderr);
        return 2;
    }
    size_t count = (size_t)(argc - 2 - first);
    struct search *queries = calloc(count, sizeof *queries);
    if (!queries) fail("calloc");
    for (size_t i = 0; i < count; ++i) {
        queries[i].count_only = 1;
        if (!expression(&queries[i], argv[first+i], 0)) {
            fputs("cgrep: unsupported count pattern\n", stderr);
            free(queries);
            return 2;
        }
    }
    const char *path = argv[argc-1];
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) fail(path);
    struct stat st;
    if (fstat(fd, &st)) fail(path);
    if (!S_ISREG(st.st_mode) || st.st_size < 0 || (uintmax_t)st.st_size > PTRDIFF_MAX) {
        fputs("cgrep: --counts requires a regular file\n", stderr);
        close(fd);
        free(queries);
        return 2;
    }
    if (st.st_size) {
        size_t n = (size_t)st.st_size;
        const unsigned char *base = map_input(fd, n, path);
        grouped(queries, count, base, n);
        if (munmap((void *)base,n)) fail(path);
    }
    if (close(fd)) fail(path);
    int status = 1;
    for (size_t i = 0; i < count; ++i) {
        if (queries[i].found) status = 0;
        if (printf("%zu\n", queries[i].found) < 0) fail("stdout");
    }
    free(queries);
    if (fflush(stdout) || ferror(stdout)) fail("stdout");
    return status;
}

int main(int argc, char **argv) {
    int first = argc > 1 && !strcmp(argv[1], "--strict-fast") ? 2 : 1;
    if (argc > first && !strcmp(argv[first], "--counts"))
        return counts(argc-first, argv+first);
    if (argc>1 && (!strcmp(argv[1],"--index") || !strcmp(argv[1],"--build-index") ||
                   !strcmp(argv[1],"--watch-index")))
        return ix_main(argc,argv);
    struct search s = {0};
    int fixed = 0, strict = 0, single = 0, other = 0, i = 1;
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
        else if (!strcmp(arg, "-j1")) single = 1;
        else if (!strcmp(arg, "-a") || !strcmp(arg, "--text")) continue;
        else if (!strcmp(arg, "-j") && i + 1 < argc && !strcmp(argv[i+1], "1")) { single = 1; ++i; }
        else if (!strcmp(arg, "--")) { ++i; break; }
        else other = 1;
    }
    if (other || argc - i != 2 || argv[i+1][0] == '-')
        return fallback(strict, argv);
    const char *path = argv[i+1];
    if (!expression(&s, argv[i], fixed)) return fallback(strict, argv);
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
        /* Prefault small and medium files while retaining demand paging
           for larger mappings. MAP_POPULATE is a best-effort hint. */
        unsigned char *base = map_input(fd, length, path);
        static char buffer[128 * 1024];
        setvbuf(stdout, buffer, _IOFBF, sizeof buffer);
        file_search(&s, base, length, single);
        if (munmap(base, length)) fail(path);
    }
    if (close(fd)) fail(path);
    if (s.count_only && s.found && printf("%zu\n", s.found) < 0) fail("stdout");
    if (fflush(stdout) || ferror(stdout)) fail("stdout");
    return s.found ? 0 : 1;
}
