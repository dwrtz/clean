static inline uint32_t short_pack(uint8x16_t a, uint8x16_t b) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t pairs = vpaddq_u8(vandq_u8(a, weights), vandq_u8(b, weights));
    uint8x8_t quads = vpadd_u8(vget_low_u8(pairs), vget_high_u8(pairs));
    uint8x8_t bytes = vpadd_u8(quads, quads);
    return vget_lane_u32(vreinterpret_u32_u8(bytes), 0);
}

static inline uint64_t short_mask(uint8x16x4_t x) {
    uint64_t lo = short_pack(x.val[0], x.val[1]);
    uint64_t hi = short_pack(x.val[2], x.val[3]);
    return lo | (hi << 32);
}

static inline size_t short_scan(const unsigned char *p, size_t n,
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
        uint8x16_t any = vorrq_u8(vorrq_u8(m.val[0], m.val[1]), vorrq_u8(m.val[2], m.val[3]));
        if (!pending && !vmaxvq_u8(any)) {
            i += 64;
            continue;
        }
        uint64_t hits = short_mask(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = short_mask(x);
        unsigned char incoming = pending;
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}

static inline size_t count_short(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    if (w == 1) return short_scan(p, n, key, 1);
    if (w == 2) return short_scan(p, n, key, 2);
    if (w == 3) return short_scan(p, n, key, 3);
    return short_scan(p, n, key, 4);
}
