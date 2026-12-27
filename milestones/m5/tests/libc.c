/* Integration with the actual malloc/free bridge and LP64 ABI. */
#include "ring.h"
#include <limits.h>
#include <stdio.h>
#include <string.h>

_Static_assert(CHAR_BIT==8 && sizeof(uint32_t)==4, "word layout");
_Static_assert(sizeof(size_t)==8 && sizeof(void *)==8, "expected LP64");
_Static_assert(sizeof(Ring)==32 && offsetof(Ring,data)==0 && offsetof(Ring,head)==8 &&
               offsetof(Ring,len)==16 && offsetof(Ring,cap)==24, "ring ABI");
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d: %s\n",__LINE__,#e); return 1; } } while (0)
enum { N=65536, ROTATE=48000, OFFSET=4096, DUP=32769 };
static uint32_t input[N+ROTATE],output[2*N+1];

int main(void)
{
    for (uint32_t i=0;i<N+ROTATE;i++) input[i]=i*UINT32_C(0x9e3779b9)+17u;
    Ring r;
    ring_init(&r);
    CHECK(!r.data && !r.head && !r.len && !r.cap);
    CHECK(!alloc32(0) && !alloc32(SIZE_MAX));
    CHECK(ring_read(&r,NULL,0) && ring_write(&r,NULL,0) && ring_append(&r,0,0));
    CHECK(!ring_append(&r,1,0) && !ring_read(&r,output,1));
    CHECK(ring_write(&r,input,N));
    CHECK(ring_read(&r,output,ROTATE));
    CHECK(!memcmp(output,input,ROTATE*sizeof(uint32_t)));
    CHECK(ring_write(&r,input+N,ROTATE));
    CHECK(r.head==ROTATE && r.len==N && r.cap==N);
    uint32_t *old=r.data;
    CHECK(!ring_reserve(&r,RING_LIMIT+1) && !ring_append(&r,SIZE_MAX,0));
    CHECK(!ring_append(&r,1,SIZE_MAX) && !ring_append(&r,r.len,1));
    CHECK(r.data==old && r.head==ROTATE && r.len==N && r.cap==N);
    /* Grow with a wrapped live source. A retained old pointer would dangle. */
    CHECK(ring_append(&r,OFFSET,DUP));
    CHECK(!r.head && r.cap==2*N && r.len==N+DUP);
    CHECK(ring_read(&r,output,N+DUP));
    CHECK(!memcmp(output,input+ROTATE,N*sizeof(uint32_t)));
    CHECK(!memcmp(output+N,input+ROTATE+OFFSET,DUP*sizeof(uint32_t)));
    CHECK(!r.len && r.head==N+DUP);
    /* Write and duplicate a wrapped half-full ring without reallocating. */
    old=r.data;
    CHECK(ring_write(&r,input,N));
    CHECK(ring_append(&r,0,N));
    CHECK(r.data==old && r.len==2*N && r.cap==2*N && r.head==N+DUP);
    CHECK(ring_reserve(&r,2*N+1));
    CHECK(!r.head && r.cap==4*N && r.len==2*N);
    memset(output,0x5a,sizeof(output));
    CHECK(!ring_read(&r,output,2*N+1));
    for (size_t j=0;j<=2*N;j++) CHECK(output[j]==UINT32_C(0x5a5a5a5a));
    CHECK(ring_read(&r,output,2*N));
    CHECK(!memcmp(output,input,N*sizeof(uint32_t)));
    CHECK(!memcmp(output+N,input,N*sizeof(uint32_t)));
    ring_destroy(&r);
    ring_destroy(&r);
    CHECK(!r.data && !r.head && !r.len && !r.cap);
    CHECK(ring_write(&r,input,1) && ring_read(&r,output,1));
    CHECK(*output==*input && r.head==1 && r.cap==4 && !r.len);
    ring_destroy(&r);
    printf("{\"status\":\"pass\",\"max_length\":%u,\"max_capacity\":%u,"
           "\"wrapped_append\":true,\"passed_reuse\":true}\n",2u*N,4u*N);
    return 0;
}
