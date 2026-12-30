#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    size_t n=v->cols;
    for (size_t i=0;i<v->rows*n;i+=n) {
        float mean=0,variance=0;
        for (size_t j=i;j<i+n;++j) mean+=v->image[j];
        mean/=(float)n;
        for (size_t j=i;j<i+n;++j) {
            float centered=v->image[j]-mean;
            out[j]=centered;
            variance+=centered*centered;
        }
        float denom=sqrtf(variance/(float)n+0x1p-16f);
        for (size_t j=i;j<i+n;++j) out[j]/=denom;
    }
}
