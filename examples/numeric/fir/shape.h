#define RANK 2
#define FREE 1
#define FLOATING 1

static Lengths layout(const size_t *d, size_t *s, size_t padding) {
    (void)s; (void)padding;
    return (Lengths){d[0]+(d[1] ? d[1]-1 : 0),d[1]};
}
