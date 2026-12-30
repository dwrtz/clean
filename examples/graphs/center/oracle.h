#define PLANES 2
static void oracle(const CleanView *v,float *out) {
    size_t size=v->rows*v->cols;
    for (size_t i=0;i<size;i+=v->cols) {
        float sum=0;
        for (size_t j=i;j<i+v->cols;++j) {
            out[j]=v->image[j]*v->image[size+j];
            sum+=out[j];
        }
        for (size_t j=i;j<i+v->cols;++j) out[size+j]=v->image[j]-sum;
    }
}
