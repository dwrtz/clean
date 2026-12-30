static void oracle(const uint8_t *p, size_t n, uint64_t *out) {
    const int lag[] = {3, 61, 48};
    for (int k=0; k<3; ++k) {
        uint64_t total = 0, max = 0;
        for (size_t i=n; i>61; --i) {
            unsigned distance = abs(p[i-1-lag[k]] - p[i-1]);
            total += distance;
            if (distance>max) max = distance;
        }
        *out++ = total;
        *out++ = max;
    }
}
