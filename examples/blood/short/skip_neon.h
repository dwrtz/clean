static inline uint32_t short_bits(uint8x16_t x) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t v = vandq_u8(x, weights);
    return vaddv_u8(vget_low_u8(v)) + 256u * vaddv_u8(vget_high_u8(v));
}

static inline uint32_t short_pack(uint8x16_t a, uint8x16_t b) {
    return short_bits(a) + 65536u * short_bits(b);
}

static inline uint32_t short_piece(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint32_t *lf) {
    uint8x16x2_t x = vld1q_u8_x2(p);
    uint8x16_t line = vdupq_n_u8(10);
    *lf = short_pack(vceqq_u8(x.val[0], line), vceqq_u8(x.val[1], line));
    uint8x16_t a = vdupq_n_u8(255), b = vdupq_n_u8(255);
    for (size_t j = 0; j < w; ++j) {
        x = vld1q_u8_x2(p + j);
        uint8x16_t k = vdupq_n_u8(key[j]);
        uint8x16_t lo = vceqq_u8(x.val[0], k), hi = vceqq_u8(x.val[1], k);
        a = vandq_u8(a, lo);
        b = vandq_u8(b, hi);
        if (!vmaxvq_u8(vorrq_u8(a, b))) return 0;
    }
    return short_pack(a, b);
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
        unsigned char incoming = pending;
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}
