#define PLANES 2
static void oracle(const CleanView *v, float *out) {
    const float *l=v->image;
    size_t size=v->rows*v->cols;
    const float *r=l+size;
    for (size_t j=0;j<size;++j) out[size+j]=(l[j]-r[j])*0.5f;
    for (size_t j=0;j<size;++j) out[j]=(l[j]+r[j])*0.5f;
}
