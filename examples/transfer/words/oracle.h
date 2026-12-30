/* Count word ends, including a word ending at EOF. */
static void oracle(const uint8_t *p, size_t n, uint64_t *out) {
    uint64_t lf = 0, ends = 0;
    int in_word = 0;
    while (n--) {
        switch (*p++) {
            case '\n': ++lf; /* fall through */
            case ' ': case '\t': case '\r': case '\v': case '\f':
                ends += in_word;
                in_word = 0;
                break;
            default: in_word = 1;
        }
    }
    out[0] = lf;
    out[1] = ends + in_word;
}
