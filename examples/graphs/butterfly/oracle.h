#define PLANES 4
static void oracle(const CleanView *v, float *out) {
    size_t n=v->rows*v->cols;
    const float *ur=v->image, *ui=ur+n, *vr=ui+n, *vi=vr+n, *wr=vi+n, *wi=wr+n;
    for (size_t j=n;j>0;--j) {
        size_t i=j-1;
        float tr=wr[i]*vr[i]-wi[i]*vi[i], ti=wr[i]*vi[i]+wi[i]*vr[i];
        out[i]=ur[i]+tr;
        out[i+n]=ui[i]+ti;
        out[i+2*n]=ur[i]-tr;
        out[i+3*n]=ui[i]-ti;
    }
}
