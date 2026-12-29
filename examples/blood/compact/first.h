static inline uint64_t compact_mask(uint8x16x4_t x) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t lo = vpaddq_u8(vandq_u8(x.val[0], weights), vandq_u8(x.val[1], weights));
    uint8x16_t hi = vpaddq_u8(vandq_u8(x.val[2], weights), vandq_u8(x.val[3], weights));
    uint8x16_t sums = vpaddq_u8(lo, hi);
    uint8x8_t bytes = vpadd_u8(vget_low_u8(sums), vget_high_u8(sums));
    return vget_lane_u64(vreinterpret_u64_u8(bytes), 0);
}

static inline size_t five_compact(const unsigned char *p, size_t n, const unsigned char *key) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= 68) {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m, y;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
        y = vld1q_u8_x4(p + i + 1);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[1])));
        y = vld1q_u8_x4(p + i + 2);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[2])));
        y = vld1q_u8_x4(p + i + 3);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[3])));
        y = vld1q_u8_x4(p + i + 4);
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[4])));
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
    while (n - i >= 5) {
        if (p[i] == 10) {
            total += pending;
            pending = 0;
        } else if (p[i] == key[0]) {
            unsigned equal = 1;
            for (size_t j = 1; j < 5; ++j) equal &= p[i + j] == key[j];
            pending |= equal;
        }
        ++i;
    }
    return total + pending;
}

#define count_five five_compact
static inline size_t count_adaptive(const unsigned char *p, size_t n, const unsigned char *key) {
    if (n < 513) return count_five(p, n, key);
    size_t singles = 0, pairs = 0;
    for (size_t i = 0; i < 512; i += 64) {
        uint8x16x4_t a = vld1q_u8_x4(p + i);
        uint8x16x4_t b = vld1q_u8_x4(p + i + 1);
        for (unsigned k = 0; k < 4; ++k) {
            a.val[k] = vceqq_u8(a.val[k], vdupq_n_u8(key[0]));
            b.val[k] = vandq_u8(a.val[k], vceqq_u8(b.val[k], vdupq_n_u8(key[1])));
        }
        singles += __builtin_popcountll(short_mask(a));
        pairs += __builtin_popcountll(short_mask(b));
    }
    if (pairs >= 4) return count_five(p, n, key);
    if (singles >= 3) return five_pair(p, n, key);
    return five_first(p, n, key);
}
#undef count_five
