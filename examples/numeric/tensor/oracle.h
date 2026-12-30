static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    for (size_t plane=0; plane<d[0]*d[1]; ++plane)
        for (size_t j=0; j<d[2]; ++j) {
            uint64_t sum=0;
            for (size_t z=0; z<d[3]*d[4]*d[5]; ++z) {
                size_t row=(plane*d[3]*d[4]+z/d[5])*s[3];
                sum += a[row+z%d[5]]*b[z*s[6]+j];
            }
            out[plane*d[2]+j]=(Answer)sum;
        }
}
