static inline size_t count_five(const unsigned char *p, size_t n, const unsigned char *key) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= 68) {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m, y;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
        y = vld1q_u8_x4(p + i + 4);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[4])));
        uint8x16_t any = vorrq_u8(vorrq_u8(m.val[0], m.val[1]), vorrq_u8(m.val[2], m.val[3]));
        if (!pending && !vmaxvq_u8(any)) {
            i += 64;
            continue;
        }
        y = vld1q_u8_x4(p + i + 1);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[1])));
        y = vld1q_u8_x4(p + i + 2);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[2])));
        y = vld1q_u8_x4(p + i + 3);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[3])));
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
    return short_tail(p, n, key, 5, i, total, pending);
}
