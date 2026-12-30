#define RANK 3
#define FREE 2
#define FLOATING 0

static Lengths layout(const size_t *d, size_t *s, size_t padding) {
    s[0] = d[2]+padding;
    s[1] = d[1]+padding;
    return (Lengths){d[0]*s[0],d[2]*s[1]};
}
