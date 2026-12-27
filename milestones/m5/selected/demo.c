/* From this directory, try
   cc -std=c17 -O3 -Isrc demo.c src/allocator.c baseline/ring.c -o demo
   ./demo
*/
#include "ring.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void show(const char *step, const Ring *r)
{
    printf("%-22s head=%zu  cap=%2zu  FIFO", step, r->head, r->cap);
    for (size_t i = 0; i < r->len; ++i)
        printf(" %" PRIu32, r->data[(r->head + i) % r->cap]);
    putchar('\n');
}

int main(void)
{
    const uint32_t input[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10};
    const uint32_t expected[] = {7, 8, 9, 10, 8, 9, 10, 7, 8, 9, 10};
    uint32_t out[sizeof expected / sizeof expected[0]];
    int status = EXIT_FAILURE;
    Ring r;
    ring_init(&r);

    if (!ring_write(&r, input, 8) || !ring_read(&r, out, 6) ||
        memcmp(out, input, 6 * sizeof *out) || !ring_write(&r, input + 8, 2))
        goto cleanup;
    show("Wrapped", &r);

    /* Copy 8, 9, 10 from slots 7, 0, 1 into free slots 2, 3, 4.
       The source and destination share storage but use distinct slots. */
    if (!ring_append(&r, 1, 3))
        goto cleanup;
    show("Appended in place", &r);

    /* Offsets stay valid when growth replaces the backing allocation.
       Passing a pointer into r.data to ring_write would be invalid. */
    if (!ring_append(&r, 0, 4))
        goto cleanup;
    show("Appended with growth", &r);

    /* Asking for two words starting at the last word must fail atomically. */
    if (ring_append(&r, 10, 2))
        goto cleanup;
    show("Rejected bad slice", &r);
    if (r.len != sizeof out / sizeof out[0] || !ring_read(&r, out, r.len) ||
        memcmp(out, expected, sizeof expected) || r.len != 0)
        goto cleanup;
    puts("Drained all 11 words in the expected order.");
    status = EXIT_SUCCESS;

cleanup:
    ring_destroy(&r);
    if (status != EXIT_SUCCESS)
        fputs("A ring operation or content check failed.\n", stderr);
    return status;
}
