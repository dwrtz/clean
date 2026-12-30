static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    for (size_t row=0; row<d[0]*d[1]; ++row)
        for (size_t x=0; x<d[2]; ++x) {
            float acc=0;
            for (size_t t=0; t<d[3]*d[4]*d[5]; ++t) {
                size_t r=t/d[5], c=t%d[5];
                size_t iz=row/d[1]+r/d[4], iy=row%d[1]+r%d[4];
                volatile float product=a[iz*s[0]+iy*s[1]+x+c]*b[r*s[3]+c];
                acc+=product;
            }
            out[row*d[2]+x]=acc;
        }
}
