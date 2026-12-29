/* Included only in disposable copies of the generated predicates. */
#include <inttypes.h>
#include <stdatomic.h>

static _Atomic uint64_t calls[4];
#define RECORD(i) atomic_fetch_add_explicit(&calls[i], 1, memory_order_relaxed)

__attribute__((destructor)) static void report_calls(void) {
    fprintf(stderr, "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n",
            calls[0], calls[1], calls[2], calls[3]);
}
