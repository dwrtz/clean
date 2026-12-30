#define RANK 4
#define FREE 2
#define FLOATING 0

static Lengths layout(const size_t *d, size_t *s, size_t padding) {
    s[0] = d[1]+(d[3] ? d[3]-1 : 0)+padding;
    s[1] = d[3]+padding;
    return (Lengths){(d[0]+(d[2] ? d[2]-1 : 0))*s[0], d[2]*s[1]};
}
