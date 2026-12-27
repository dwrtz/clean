#include "table.h"
#include <stdio.h>

int main(void)
{
    Table t = {0};
    size_t out = 0;
    bool ok = true;
    for (size_t k = 1; k <= 1024 && ok; ++k)
        ok = table_put(&t, k, 3*k);
    if (ok)
        ok = table_get(&t, 1024, &out) && out == 3072;
    if (ok)
        printf("keys %zu, slots %zu, value at 1024 is %zu\n", t.used, t.cap, out);
    table_destroy(&t);
    return ok ? 0 : 1;
}
