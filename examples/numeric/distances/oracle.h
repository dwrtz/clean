static void oracle(const size_t *d, const size_t *s, const Input *a,
                   const Input *b, Answer *out) {
    for (size_t i=0; i<d[0]; ++i)
        for (size_t j=0; j<d[1]; ++j) {
            int64_t aa=0,ab=0,bb=0;
            for (size_t z=0; z<d[2]; ++z) {
                int x=a[i*s[0]+z], y=b[j*s[1]+z];
                aa+=x*x; ab+=x*y; bb+=y*y;
            }
            out[i*d[1]+j]=(Answer)(aa+bb-2*ab);
        }
}
