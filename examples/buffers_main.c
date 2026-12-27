/* The build command includes the verified header in this host unit. */
#include <stdio.h>

int main(void) {
    uint32_t words[2049];
    unsigned char bytes[4097];
    for (unsigned n=0;n<=1024;++n) {
        for (unsigned i=0;i<2049;++i) words[i]=i+1;
        cl_compact(words,n);
        for (unsigned i=0;i<2049;++i)
            if (words[i]!=(i<n?2*i+2:i+1)) return 1;
        for (unsigned i=0;i<4097;++i) bytes[i]=123;
        cl_clear(bytes,4*n);
        for (unsigned i=0;i<4097;++i)
            if (bytes[i]!=(i<4*n?0:123)) return 1;
    }
    puts("In-place compaction and byte clearing passed");
    return 0;
}
