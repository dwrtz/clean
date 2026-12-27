#include <stdint.h>

uint64_t cl_space(uint64_t c) {
    return c == 32ULL ? 1ULL : (c >= 9ULL ? (c <= 13ULL ? 1ULL : 0ULL) : 0ULL);
}

uint64_t cl_digit(uint64_t c) {
    return c - 48ULL <= 9ULL ? 1ULL : 0ULL;
}

uint64_t cl_letter(uint64_t c) {
    return c == 95ULL ? 1ULL : (c - 97ULL < 26ULL ? 1ULL : 0ULL);
}

uint64_t cl_fits(uint64_t n, uint64_t d) {
    return n < 1844674407370955161ULL ? 1ULL :
        (n == 1844674407370955161ULL ? (d <= 5ULL ? 1ULL : 0ULL) : 0ULL);
}

uint64_t cl_push(uint64_t n, uint64_t d) {
    return 10ULL * n + d;
}

uint64_t cl_op(uint64_t c, uint64_t next) {
    return next == 61ULL ?
        (c == 60ULL ? 316ULL :
        (c == 62ULL ? 318ULL :
        (c == 61ULL ? 317ULL :
        (c == 33ULL ? 289ULL : 0ULL)))) : c;
}

uint64_t cl_prec(uint64_t op) {
    return op == 124ULL ? 1ULL :
        (op == 94ULL ? 2ULL :
        (op == 38ULL ? 3ULL :
        (op == 317ULL ? 4ULL :
        (op == 289ULL ? 4ULL :
        (op == 60ULL ? 5ULL :
        (op == 62ULL ? 5ULL :
        (op == 316ULL ? 5ULL :
        (op == 318ULL ? 5ULL :
        (op == 43ULL ? 6ULL :
        (op == 45ULL ? 6ULL :
        (op == 42ULL ? 7ULL : 0ULL)))))))))));
}

uint64_t cl_room(uint64_t used, uint64_t extra, uint64_t capacity) {
    return used <= capacity ? (extra <= capacity - used ? 1ULL : 0ULL) : 0ULL;
}

uint64_t cl_fuel(uint64_t budget) {
    return budget == 0ULL ? 0ULL : budget - 1ULL;
}

uint64_t cl_bind(uint64_t prec, uint64_t floor) {
    return prec == 0ULL ? 0ULL : (prec < floor ? 0ULL : prec + 1ULL);
}

uint64_t cl_test(uint64_t prec) {
    return prec == 4ULL ? 1ULL : (prec == 5ULL ? 1ULL : 0ULL);
}

uint64_t cl_spelling(uint64_t op, uint64_t lean) {
    return lean == 0ULL ?
        (op < 256ULL ? op : op - 256ULL + 61ULL * 256ULL) :
        (op == 317ULL ? 61ULL :
        (op == 289ULL ? 226ULL + 137ULL * 256ULL + 160ULL * 65536ULL :
        (op == 316ULL ? 226ULL + 137ULL * 256ULL + 164ULL * 65536ULL :
        (op == 318ULL ? 226ULL + 137ULL * 256ULL + 165ULL * 65536ULL :
        (op == 38ULL ? op * 65793ULL :
        (op == 94ULL ? op * 65793ULL :
        (op == 124ULL ? op * 65793ULL : op)))))));
}
