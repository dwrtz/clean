#ifndef C_LEAN_M9_TABLE_H
#define C_LEAN_M9_TABLE_H

#include <stdbool.h>
#include <stddef.h>

/* Initialize with {0}. Do not copy, alias or edit a live record.
   This layout includes used and is incompatible with M8. */
typedef struct {
    size_t *keys;
    size_t *values;
    size_t cap;
    size_t used;
} Table;

/* Nonzero keys, arbitrary size_t values. False leaves the mapping intact. */
bool table_put(Table *t, size_t k, size_t v);
/* out must point to a separate initialized writable word. Unchanged on miss. */
bool table_get(Table *t, size_t k, size_t *out);
/* Frees both arrays and resets all fields. Safe on an empty record. */
bool table_destroy(Table *t);

#endif
