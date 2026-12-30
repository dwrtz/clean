/* The oracle, allocation, CSR construction, and checks are outside the timer. */
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "kernel.h"
#include "oracle.h"

_Static_assert(sizeof(float)==4 && sizeof(size_t)==8, "Apple ABI");
_Static_assert(PLANES>=1 && PLANES<=4, "output layout");
static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW,&ts)) abort();
    return (uint64_t)ts.tv_sec*1000000000 + ts.tv_nsec;
}

static uint32_t state=73;
static uint32_t draw(void) {
    state=state*1664525u+1013904223u;
    return state;
}

static void *array(size_t n, size_t width) {
    void *p=calloc(n ? n : 1,width);
    if (!p) abort();
    return p;
}

static void trial(size_t r,size_t n,size_t k,const unsigned char *data,size_t bytes,int kind) {
    size_t cells=r*n, words=6*cells+r*k+n*k;
    if (r>512 || n>512 || k>512 || (data && (!cells || bytes!=4*words))) abort();
    float *x=array(words,sizeof *x), *values=array(n*k,sizeof *values);
    size_t *offset=array(n+1,sizeof *offset), *index=array(n*k,sizeof *index);
    for (size_t i=0;i<words;++i) {
        uint32_t u;
        if (data) memcpy(&u,data+4*i,4);
        else u=draw();
        x[i]=(float)((int)(u >> 8)-8388608)*0x1p-23f;
        if (kind==1) x[i]=(i&1) ? -0.0f : 0.0f;
        if (kind==2) x[i]=(i%3==0) ? -1.0f : 1.0f;
    }
    const float *lhs=x+6*cells, *rhs=lhs+r*k;
    size_t pos=0;
    for (size_t i=0;i<n;++i) {
        offset[i]=pos;
        for (size_t j=0;j<k;++j) {
            float v=rhs[i*k+j];
            if (i%13==0 || (v<0.75f && v>-0.75f)) continue;
            index[pos]=j;
            values[pos++]=v;
        }
    }
    offset[n]=pos;
    CleanView view={r,n,k,x,lhs,rhs,values,offset,index};
    size_t count=PLANES*cells, len=count*sizeof(float);
    float *out=array(count,sizeof *out), *want=array(count,sizeof *want);
    memset(out,0xa5,len);
    if (cells) oracle(&view,want);
    compute(&view,out);
    if (memcmp(want,out,len)) {
        for (size_t i=0;i<count;++i) if (memcmp(want+i,out+i,sizeof(float))) {
            fprintf(stderr,"%zux%zux%zu case %d cell %zu expected %a got %a\n",
                    r,n,k,kind,i,(double)want[i],(double)out[i]);
            break;
        }
        abort();
    }
    if (data) {
        void (*volatile call)(const CleanView *,float *)=compute;
        size_t rounds=1+131072/cells;
        uint64_t start=now();
        for (size_t j=0;j<rounds;++j) call(&view,out);
        uint64_t elapsed=now()-start;
        if (!elapsed || memcmp(out,want,len)) abort();
        uint64_t sum=0;
        for (size_t i=0;i<len;++i) sum=sum*257+((unsigned char*)out)[i];
        printf("%llu %llu\n",(unsigned long long)elapsed,(unsigned long long)sum);
    }
    free(x); free(values); free(offset); free(index); free(out); free(want);
}

int main(int argc, char **argv) {
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fegetround()!=FE_TONEAREST || (fpcr & ((1u<<24)|3u))) return 3;
    if (argc==1) {
        const size_t edge[]={0,1,2,3,4,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,511,512};
        size_t w=sizeof edge/sizeof *edge;
        for (size_t j=0;j<w;++j) {
            trial(3,edge[j],17,NULL,0,1);
            trial(edge[j],13,9,NULL,0,2);
            trial(7,19,edge[j],NULL,0,0);
        }
        for (int j=0;j<96;++j) {
            size_t r=1+(draw()>>24)%53, n=1+(draw()>>24)%153, k=1+(draw()>>24)%89;
            trial(r,n,k,NULL,0,0);
        }
        printf("%zu independent differential cases\n",3*w+96);
        return 0;
    }
    if (argc!=2) return 1;
    size_t n=strtoull(argv[1],NULL,10);
    if (n<6 || n>1u<<26) return 1;
    unsigned char *raw=array(n,1);
    if (fread(raw,1,n,stdin)!=n || getchar()!=EOF) return 1;
    trial(raw[0]+256u*raw[1],raw[2]+256u*raw[3],raw[4]+256u*raw[5],raw+6,n-6,0);
    free(raw);
    return 0;
}
