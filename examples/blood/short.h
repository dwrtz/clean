static inline uint32_t short_piece(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint32_t *lf) {
    __m256i x = _mm256_loadu_si256((const __m256i_u *)p);
    *lf = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8(10)));
    __m256i m = _mm256_set1_epi8(-1);
    for (size_t j = 0; j < w; ++j) {
        x = _mm256_loadu_si256((const __m256i_u *)(p + j));
        __m256i eq = _mm256_cmpeq_epi8(x, _mm256_set1_epi8((char)key[j]));
        m = _mm256_and_si256(m, eq);
    }
    return (uint32_t)_mm256_movemask_epi8(m);
}

static inline uint64_t short_block(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint64_t *lf) {
    uint32_t a, b;
    uint64_t lo = short_piece(p, key, w, &a);
    uint64_t hi = short_piece(p + 32, key, w, &b);
    *lf = a | ((uint64_t)b << 32);
    return lo | (hi << 32);
}

static inline size_t count_short(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= w + 63) {
        uint64_t nl;
        uint64_t hits = short_block(p + i, key, w, &nl);
        unsigned long long diff;
        pending = _subborrow_u64(pending, nl, hits, &diff);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}
