/* A column and row pointer walk. Compute the complete dot product before
   writing a single result. */
static void oracle(size_t m, size_t n, size_t k, const uint8_t *a,
                   const uint8_t *b, uint64_t *dst) {
    for (size_t col = 0; col < n; ++col) {
        const uint8_t *row = a;
        for (size_t r = 0; r < m; ++r, row += k) {
            uint64_t sum = 0;
            for (size_t t = k; t > 0; --t)
                sum += (unsigned)row[t-1] * b[(t-1)*n+col];
            dst[r*n+col] = sum;
        }
    }
}
