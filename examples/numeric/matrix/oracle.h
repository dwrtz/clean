static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    for (size_t col=0; col<d[1]; ++col)
        for (size_t r=0; r<d[0]; ++r) {
            uint64_t sum=0;
            for (size_t k=d[2]; k>0; --k)
                sum += a[r*s[0]+k-1] * b[(k-1)*s[1]+col];
            out[r*d[1]+col]=(Answer)sum;
        }
}
