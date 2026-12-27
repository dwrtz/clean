#include "cl48.h"
#include "transfers.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); exit(1); } } while (0)

/* Two disjoint planes in one allocation, as in the capture ring. */
static void check_stereo(unsigned n) {
    float *in=malloc((2*n+2)*sizeof(float));
    float *planes=malloc((2*n+4)*sizeof(float));
    CHECK(in && planes);
    float *left=planes+1, *right=left+n+2;
    for (unsigned j=0;j<2*n+2;j++) in[j]=(float)j;
    for (unsigned j=0;j<2*n+4;j++) planes[j]=-1;
    cl_stereo(left,right,in+1,n);
    CHECK(left[-1]==-1 && left[n]==-1 && right[-1]==-1 && right[n]==-1);
    for (unsigned i=0;i<n;i++) {
        CHECK(left[i]==(float)(2*i+1));
        CHECK(right[i]==(float)(2*i+2));
    }
    for (unsigned j=0;j<2*n+2;j++) CHECK(in[j]==(float)j);
    free(planes);
    free(in);
}

/* Pick one lane of a subspan. Both guards and every other lane must survive. */
static void check_channel(unsigned n, unsigned step, unsigned lane) {
    static float in[CL48_TILE*CL48_MAX_CHANNELS+2], out[CL48_TILE*CL48_MAX_CHANNELS+2];
    float mono[CL48_TILE+2];
    /* Keep a complete guard frame for empty calls with a nonzero lane. */
    unsigned end=(n ? n : 1)*step+1;
    for (unsigned j=0;j<=end;j++) {
        in[j]=(float)j;
        out[j]=-1;
    }
    for (unsigned j=0;j<n+2;j++) mono[j]=-1;
    cl_gather(mono+1,in+1+lane,n,step);
    CHECK(mono[0]==-1 && mono[n+1]==-1);
    for (unsigned i=0,j=lane+1;i<n;i++,j+=step) CHECK(mono[i+1]==(float)j);
    cl_scatter(out+1+lane,mono+1,n,step);
    for (unsigned j=0;j<=end;j++) {
        CHECK(in[j]==(float)j);
        int selected=n && j>0 && j<end && (j-1)%step==lane;
        CHECK(out[j]==(selected ? (float)j : -1));
    }
}

int main(void) {
    unsigned lengths[]={0,1,15,16,17,255,256,257,471,CL48_TILE-1,CL48_TILE};
    for (size_t i=0;i<sizeof lengths/sizeof *lengths;i++) {
        unsigned n=lengths[i];
        check_stereo(n);
        for (unsigned step=1;step<=CL48_MAX_CHANNELS;step++) {
            check_channel(n,step,0);
            if (step>2) check_channel(n,step,step/2);
            if (step>1) check_channel(n,step,step-1);
        }
    }
    check_stereo(1048576);
    puts("PASS stereo, channel gather and strided scatter with guard lanes");
    return 0;
}
