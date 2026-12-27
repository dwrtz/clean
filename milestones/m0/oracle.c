int byte_distance(unsigned char a, unsigned char b);

/* A second formulation of |a-b|. Separate translation unit, LTO off. */
int main(void) {
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            int smaller = (a < b) ? a : b;
            if (byte_distance((unsigned char)a, (unsigned char)b) != a + b - 2 * smaller)
                return 1;
        }
    }
    return 0;
}
