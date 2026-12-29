static inline size_t count_adaptive(const unsigned char *p, size_t n, const unsigned char *key) {
    if (n < 4097) return five_first(p, n, key);
    size_t singles = 0, pairs = 0;
    for (size_t i = 0; i < 4096; i += 64) {
        uint8x16x4_t a = vld1q_u8_x4(p + i);
        uint8x16x4_t b = vld1q_u8_x4(p + i + 1);
        for (unsigned k = 0; k < 4; ++k) {
            a.val[k] = vceqq_u8(a.val[k], vdupq_n_u8(key[0]));
            b.val[k] = vandq_u8(a.val[k], vceqq_u8(b.val[k], vdupq_n_u8(key[1])));
        }
        singles += __builtin_popcountll(short_mask(a));
        pairs += __builtin_popcountll(short_mask(b));
    }
    if (pairs >= 18) return count_five(p, n, key);
    if (singles >= 12) return five_pair(p, n, key);
    return five_first(p, n, key);
}
