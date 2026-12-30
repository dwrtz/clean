#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    size_t width=(v->cols+1)/2;
    for (size_t i=0;i<v->rows;++i) {
        const float *src=v->image+i*v->cols;
        float *dst=out+i*v->cols;
        for (size_t j=0;j<width;++j) {
            float delta=src[j+1<width?j+1:j]-src[j];
            dst[2*j]=src[j]+delta*0.0f;
            if (2*j+1<v->cols) dst[2*j+1]=src[j]+delta*0.5f;
        }
    }
}
