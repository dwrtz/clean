static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    for (size_t x=0; x<d[1]; ++x)
        for (size_t y=0; y<d[0]; ++y) {
            uint64_t sum = 0;
            for (size_t r=0; r<d[2]; ++r)
                for (size_t c=0; c<d[3]; ++c)
                    sum += b[r*s[1]+c] * a[(y+d[2]-1-r)*s[0] + x+d[3]-1-c];
            out[y*d[1]+x] = (Answer)sum;
        }
}
