#define RANK 6
#define FREE 3
#define FLOATING 0

static Lengths layout(const size_t *d, size_t *s, size_t padding) {
    s[3] = d[5]+padding;
    s[2] = d[4]*s[3];
    s[1] = d[3]*s[2];
    s[0] = d[1]*s[1];
    s[6] = d[2]+padding;
    s[5] = d[5]*s[6];
    s[4] = d[4]*s[5];
    return (Lengths){d[0]*s[0],d[3]*s[4]};
}
