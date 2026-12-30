#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    for (size_t j=0;j<v->cols;++j) {
        const float *w=v->rhs+j*v->depth;
        for (size_t i=0;i<v->rows;++i) {
            const float *x=v->lhs+i*v->depth;
            float a=0;
            for (size_t p=0;p<v->depth;++p) a+=x[p]*w[p];
            size_t z=i*v->cols+j;
            out[z]=fmaxf(a+v->image[z],0.0f);
        }
    }
}
