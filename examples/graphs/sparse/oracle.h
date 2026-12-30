#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    for (size_t j=0;j<v->cols;++j) {
        for (size_t i=0;i<v->rows;++i) out[i*v->cols+j]=0;
        for (size_t l=v->offset[j];l<v->offset[j+1];++l) {
            size_t k=v->index[l];
            for (size_t i=0;i<v->rows;++i) out[i*v->cols+j]+=v->lhs[i*v->depth+k]*v->values[l];
        }
    }
}
