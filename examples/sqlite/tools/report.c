/* Recompute the paired medians from the unrounded elapsed times. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CASES=7, PAIRS=12, RUNS=3, N=PAIRS*RUNS };
struct stats {
    char name[48];
    long long rows,bytes,sum;
    double upstream[N],candidate[N],ratio[N],cpu[N],control[PAIRS];
};

static _Noreturn void fail(const char *file) {
    fprintf(stderr,"Missing, inconsistent or malformed benchmark data in %s\n",file);
    exit(1);
}

static void read_run(struct stats *cases,int run,const char *file) {
    FILE *f=fopen(file,"r");
    char line[1024];
    if (!f || !fgets(line,sizeof line,f) || strncmp(line,"case,pair,",10)) fail(file);
    for (int k=0;k<CASES;++k) {
        struct stats *s=cases+k;
        for (int j=0;j<PAIRS;++j) {
            char name[48];
            int pair,ra,rb;
            long long rows,bytes,sum,a,b,ca,cb;
            if (!fgets(line,sizeof line,f) ||
                sscanf(line,"%47[^,],%d,%*[^,],%lld,%lld,%lld,%d,%d,%lld,%lld,"
                       "%*f,%*f,%*f,%lld,%lld",
                       name,&pair,&rows,&bytes,&sum,&ra,&rb,&a,&b,&ca,&cb)!=11 ||
                pair!=j+1 || ra<=0 || rb<=0 || a<=0 || b<=0 || ca<=0 || cb<=0) fail(file);
            if (!run && !j) {
                strcpy(s->name,name);
                s->rows=rows;
                s->bytes=bytes;
                s->sum=sum;
            }
            if (strcmp(s->name,name) || rows!=s->rows || bytes!=s->bytes || sum!=s->sum)
                fail(file);
            double x=(double)a/ra,y=(double)b/rb;
            if (run==RUNS) {
                s->control[j]=x/y;
            } else {
                int i=run*PAIRS+j;
                s->upstream[i]=x;
                s->candidate[i]=y;
                s->ratio[i]=x/y;
                s->cpu[i]=((double)ca/ra)/((double)cb/rb);
            }
        }
    }
    if (fgets(line,sizeof line,f) || ferror(f) || fclose(f)) fail(file);
}

static int compare(const void *a,const void *b) {
    double x=*(const double *)a,y=*(const double *)b;
    return (x>y)-(x<y);
}

static double median(double *a,int n) {
    qsort(a,n,sizeof *a,compare);
    return (a[n/2-1]+a[n/2])/2;
}

int main(int argc,char **argv) {
    if (argc!=RUNS+2) {
        fputs("usage: report sql.csv repeat1.csv repeat2.csv control.csv\n",stderr);
        return 2;
    }
    struct stats cases[CASES]={0};
    for (int i=0;i<=RUNS;++i) read_run(cases,i,argv[i+1]);
    puts("case             stock us   tuned us   paired    Q1     Q3     CPU    A/A");
    for (int k=0;k<CASES;++k) {
        struct stats *s=cases+k;
        double speed=median(s->ratio,N);
        printf("%-15s %9.2f %10.2f   %5.3f  %5.3f  %5.3f  %5.3f  %5.3f\n",s->name,
               median(s->upstream,N)/1000,median(s->candidate,N)/1000,speed,
               median(s->ratio,N/2),median(s->ratio+N/2,N/2),
               median(s->cpu,N),median(s->control,PAIRS));
    }
    return 0;
}
