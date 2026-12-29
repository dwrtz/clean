static inline size_t packed_scan(const unsigned char *p, size_t n,
                                const unsigned char *key, size_t w) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= w + 63) {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
        for (size_t j = 1; j < w; ++j) {
            uint8x16x4_t y = vld1q_u8_x4(p + i + j);
            for (unsigned k = 0; k < 4; ++k)
                m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[j])));
        }
        uint64_t hits = compact_mask(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = compact_mask(x);
        unsigned char incoming = pending;
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}

static inline size_t count_packed(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    if (w == 1) return packed_scan(p, n, key, 1);
    if (w == 2) return packed_scan(p, n, key, 2);
    if (w == 3) return packed_scan(p, n, key, 3);
    return packed_scan(p, n, key, 4);
}
