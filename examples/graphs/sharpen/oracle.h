#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    size_t h=v->rows, w=v->cols;
    const float *p=v->image;
    for (size_t x=0;x<w;++x) {
        for (size_t y=0;y<h;++y) {
            size_t i=y*w+x;
            float f=5*p[i];
            f-=p[y==0?i:i-w];
            f-=p[y+1==h?i:i+w];
            f-=p[x==0?i:i-1];
            out[i]=f-p[x+1==w?i:i+1];
        }
    }
}
