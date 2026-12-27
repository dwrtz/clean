#ifndef CLEAN_CHECKED_H
#define CLEAN_CHECKED_H
#include <stdint.h>

uint64_t cl_space(uint64_t);
uint64_t cl_digit(uint64_t);
uint64_t cl_letter(uint64_t);
uint64_t cl_fits(uint64_t, uint64_t);
uint64_t cl_push(uint64_t, uint64_t);
uint64_t cl_op(uint64_t, uint64_t);
uint64_t cl_prec(uint64_t);
uint64_t cl_room(uint64_t, uint64_t, uint64_t);
uint64_t cl_bind(uint64_t, uint64_t);
uint64_t cl_test(uint64_t);
/* Up to three UTF-8 bytes, first byte in the low octet. */
uint64_t cl_spelling(uint64_t, uint64_t);
uint64_t cl_fuel(uint64_t);
#endif
