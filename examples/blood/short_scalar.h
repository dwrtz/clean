static inline size_t short_tail(const unsigned char *p, size_t n,
                                const unsigned char *key, size_t w,
                                size_t i, size_t total, unsigned char pending) {
    for (; i < n; ++i) {
        if (p[i] == 10) {
            total += pending;
            pending = 0;
        } else if (w <= n - i) {
            unsigned equal = 1;
            for (size_t j = 0; j < w; ++j) equal &= p[i + j] == key[j];
            pending |= equal;
        }
    }
    return total + pending;
}

static inline size_t count_scalar(const unsigned char *p, size_t n,
                                  const unsigned char *key, size_t w) {
    return short_tail(p, n, key, w, 0, 0, 0);
}
