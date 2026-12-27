#ifndef CLEAN_PARALLEL_CLIP_H
#define CLEAN_PARALLEL_CLIP_H
#include <stddef.h>

/* Supply n live, initialized words in each of two disjoint arrays.
   Only n == 0 permits null. Keep src stable and both arrays live, with dst
   exclusive to this call until return. Ensure no cancellation can occur.
   The caller counts toward workers. Zero requests sequential execution. */
size_t parallel_clip(const size_t *src, size_t *dst, size_t n,
                     size_t ceiling, size_t workers);
size_t clip_chunk(const size_t *src, size_t *dst, size_t n, size_t ceiling);
#endif
