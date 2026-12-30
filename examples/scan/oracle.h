static void oracle(const uint8_t *p, size_t n, uint64_t *out) {
    out[0]=out[1]=0;
    out[2]=255;
    for (size_t k=1; k<n; k++) {
        unsigned a = p[k-1], b = p[k];
        unsigned older = k==1 ? 99 : k==2 ? 41 : p[k-3];
        if (a>=10 && a<=17) {
            if (b>older) out[0] += a^b;
            unsigned v = (b+older)%256;
            if (v>out[1]) out[1]=v;
        }
        unsigned u = older>b ? older : b;
        if (u<out[2]) out[2]=u;
    }
}
