#define RANK 6
#define FREE 3
#define FLOATING 1

static Lengths layout(const size_t *d, size_t *s, size_t padding) {
    size_t depth = d[0]+(d[3] ? d[3]-1 : 0);
    size_t height = d[1]+(d[4] ? d[4]-1 : 0);
    s[1] = d[2]+(d[5] ? d[5]-1 : 0)+padding;
    s[0] = height*s[1];
    s[3] = d[5]+padding;
    s[2] = d[4]*s[3];
    return (Lengths){depth*s[0], d[3]*s[2]};
}
