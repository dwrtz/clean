#include "dispatch.h"
#include <inttypes.h>
#include <stdio.h>

int main(void)
{
    size_t cap, ready;
    uint64_t age, oldest, now;
    unsigned closing;
    for (;;) {
        const int n = scanf("%zu %" SCNu64 " %zu %" SCNu64 " %" SCNu64 " %u",
                            &cap, &age, &ready, &oldest, &now, &closing);
        if (n == EOF)
            return ferror(stdin) ? 1 : 0;
        if (n != 6 || closing > 1)
            return 1;
        CMDecision d = cm_decide((CMPolicy){cap,age},ready,oldest,now,closing != 0);
        if (printf("%zu %" PRIu64 " %u\n", d.take,d.delay_ns,(unsigned)d.trigger) < 0)
            return 1;
    }
}
