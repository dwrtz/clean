/* Drive both ends of the PCM pipe and require every due sample before
   sending more input. A batch-at-EOF implementation must fail this test. */
#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); exit(1); } } while(0)
enum { FRAMES = 4099, MAX_CH = 7, EXTRA = 144 };
static float input[(FRAMES+EXTRA)*MAX_CH], ref[(FRAMES+EXTRA)*MAX_CH];
static unsigned char output[sizeof ref];

static void receive(int fd, size_t *have, size_t due) {
    CHECK(due<=sizeof output);
    while (*have<due) {
        ssize_t n=read(fd,output+*have,due-*have);
        CHECK(n>0);
        *have+=(size_t)n;
    }
}

/* The command and library share the same sample format on x86-64 Linux. */
static void run(char *const args[], unsigned channels, size_t bytes,
                unsigned padding, int code) {
    int in[2],out[2],err[2];
    CHECK(!pipe(in) && !pipe(out) && !pipe(err));
    pid_t child=fork();
    CHECK(child>=0);
    if (!child) {
        if (dup2(in[0],0)<0 || dup2(out[1],1)<0 || dup2(err[1],2)<0) _exit(126);
        for (int j=0;j<2;j++) { close(in[j]); close(out[j]); close(err[j]); }
        execv("./build/cl48",args);
        _exit(127);
    }
    close(in[0]); close(out[1]); close(err[1]);
    alarm(10);
    const size_t stride=channels*sizeof(float);
    size_t have=0;
    for (size_t pos=0;pos<bytes;) {
        size_t fragment=pos==0 ? stride : pos==stride ? 1 : 1+pos*53%613;
        if (fragment>bytes-pos) fragment=bytes-pos;
        CHECK(write(in[1],(const unsigned char *)input+pos,fragment)==(ssize_t)fragment);
        pos+=fragment;
        receive(out[0],&have,((pos/stride)*147+159)/160*stride);
    }
    close(in[1]);
    size_t frames=((bytes/stride+padding)*147+159)/160;
    receive(out[0],&have,frames*stride);
    char msg[1024]={0};
    CHECK(read(out[0],msg,1)==0 && !memcmp(output,ref,have));
    close(out[0]);
    ssize_t got=read(err[0],msg,sizeof msg-1);
    CHECK(got>=0);
    close(err[0]);
    int status;
    CHECK(waitpid(child,&status,0)==child && WIFEXITED(status) && WEXITSTATUS(status)==code);
    alarm(0);
    if (code==1) CHECK(strstr(msg,"truncated"));
    else if (code) CHECK(got>0);
    else if (padding) {
        char counts[128];
        snprintf(counts,sizeof counts,"input_frames=%d padding_frames=%u output_frames=%zu ",FRAMES,padding,frames);
        CHECK(strstr(msg,counts));
    } else CHECK(!got);
}

int main(void) {
    run((char*[]){"cl48","--tail",NULL},2,0,0,0);
    char *bad[][4]={{"cl48","-b","0"},{"cl48","-b","3.5"},{"cl48","-t","-1"},
                    {"cl48","-c","65"},{"cl48","-q","other"},{"cl48","--unknown"},{"cl48","-b"}};
    for (size_t i=0;i<sizeof bad/sizeof bad[0];i++) run(bad[i],2,0,0,2);
    unsigned channels[]={1,2,7};
    char *names[]={"fast","hifi","linear"};
    for (unsigned q=0;q<3;q++) {
        unsigned c=channels[q];
        size_t stride=c*sizeof(float), bytes=stride*FRAMES;
        char count[]={(char)('0'+c),0};
        cl48 *d=cl48_create(c,1,(cl48_quality)q,0);
        CHECK(d);
        unsigned pad=cl48_taps(d)-1;
        CHECK(pad<EXTRA);
        memset(input,0,sizeof input);
        for (unsigned i=0;i<c*FRAMES;i++) input[i]=(int)(i%251)*0.006f-0.75f;
        memcpy(ref,input,sizeof input);
        CHECK(cl48_interleaved(d,ref,FRAMES+pad)==((FRAMES+pad)*147+159)/160);
        cl48_destroy(d);
        if (q==1) run((char*[]){"cl48",NULL},c,bytes,0,0);
        run((char*[]){"cl48","-c",count,"-q",names[q],"-b","29",NULL},c,bytes,0,0);
        run((char*[]){"cl48","-c",count,"-q",names[q],"-t","2","--spin",NULL},c,bytes,0,0);
        run((char*[]){"cl48","-c",count,"-q",names[q],"-b","1","--tail","--stats",NULL},c,bytes,pad,0);
        run((char*[]){"cl48","-c",count,"-q",names[q],"--tail",NULL},c,bytes+stride-1,0,1);
    }
    puts("PASS PCM command, fragmented frames, immediate output, draining and error paths");
    return 0;
}
