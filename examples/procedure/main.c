#include <stdio.h>

int main(void) {
    uint64_t a[258];
    for (unsigned i=0;i<258;++i) a[i]=i;
    for (unsigned n=0;n<258;++n) {
        struct cl_state s={n,89,a};
        cl_sample(&s);
        if (s.value!=(n ? n-1 : 0) || s.left!=n) return 1;
        s.value=UINT64_MAX-n;
        cl_fill(&s);
        if (s.left || s.value!=UINT64_MAX-n) return 1;
        for (unsigned i=0;i<258;++i) {
            if (a[i]!=(i<n ? UINT64_MAX-n : i)) return 1;
            a[i]=i;
        }
    }
    puts("Checked calls, branch and reverse fill for lengths 0 through 257");
    return 0;
}
