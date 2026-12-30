/* Reconstruct the statistics independently from a histogram. */
static void oracle(const uint8_t *p, size_t n, uint64_t *out) {
    uint64_t h[256] = {0};
    for (size_t i=0; i<n; i++) h[p[i]]++;
    out[0] = 255;
    out[1] = out[2] = out[3] = 0;
    for (unsigned y=0; y<256; y++) {
        if (!h[y]) continue;
        if (y < out[0]) out[0] = y;
        out[1] = y;
        out[2] += h[y]*y;
        if (y <= 15 || y >= 236) out[3] += h[y];
    }
}
