#define PLANES 1
static void oracle(const CleanView *v, float *out) {
    size_t w=v->cols,h=v->rows;
    const float *current=v->image, *previous=current+w*h;
    for (size_t i=0;i<w*h;++i) {
        float a=current[i-(i%w!=0)], b=current[i+(i%w!=w-1)];
        float c=current[i<w?i:i-w], d=current[i+w>=w*h?i:i+w];
        float curvature=((a+b)+(c+d))-4*current[i];
        out[i]=(2*current[i]-previous[i])+0.25f*curvature;
    }
}
