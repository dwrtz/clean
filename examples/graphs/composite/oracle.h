#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    size_t n=v->rows*v->cols;
    const float *front=v->image, *back=front+n, *alpha=back+n;
    for (size_t i=0;i<n;++i) {
        float a=fabsf(*alpha++);
        *out++=(*front++)*a+(*back++)*(1.0f-a);
    }
}
