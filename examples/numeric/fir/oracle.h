static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    (void)s;
    for (size_t n=d[0]; n>0; --n) {
        float value = 0;
        for (size_t tap=d[1]; tap>0; --tap) {
            volatile float product = a[n-1+(d[1]-tap)]*b[tap-1];
            value += product;
        }
        out[n-1] = value;
    }
}
