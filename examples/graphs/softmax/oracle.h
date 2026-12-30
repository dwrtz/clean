#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    for (size_t r=0;r<v->rows;++r) {
        const float *p=v->image+r*v->cols;
        float *y=out+r*v->cols;
        float largest=*p, denom=0;
        for (size_t j=1;j<v->cols;++j) largest=fmaxf(largest,p[j]);
        for (size_t j=0;j<v->cols;++j) {
            y[j]=expf(p[j]-largest);
            denom+=y[j];
        }
        for (size_t j=v->cols;j>0;--j) y[j-1]/=denom;
    }
}
