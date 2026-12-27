/* Compare the native simulator to the published traces. The historical
   timestamps are input, so OS scheduler variation never enters this test. */
#define _POSIX_C_SOURCE 200809L
#include "cl48_async.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); exit(1); } } while(0)

static double number(const char *field) {
    char *end;
    double n=strtod(field,&end);
    CHECK(*field && !*end && isfinite(n));
    return n;
}

/* These benchmark logs have simple comma-separated fields with no quotes
   or empty values. Recompute the throughput and worker counters, and require
   all thread counts and wait policies to agree on the sample checksum. */
typedef struct {
    char *names[48], *values[48];
    unsigned count;
} record;

static unsigned split(char *line, char **fields) {
    unsigned count=0;
    char *rest;
    for (char *p=strtok_r(line,",\r\n",&rest);p;p=strtok_r(NULL,",\r\n",&rest)) {
        CHECK(count<48);
        fields[count++]=p;
    }
    return count;
}

static const char *get(const record *row, const char *name) {
    for (unsigned i=0;i<row->count;i++)
        if (!strcmp(row->names[i],name)) return row->values[i];
    fprintf(stderr,"missing benchmark column %s\n",name);
    exit(1);
}

static void benchmarks(const char *mode, unsigned expected) {
    static struct { char key[128]; double checksum; } groups[200];
    static unsigned ngroups;
    char path[128],header[1024],line[1024];
    int async=!strcmp(mode,"async_bench"),lanes=!strcmp(mode,"lanes");
    snprintf(path,sizeof path,"results/%s.csv",mode);
    FILE *fp=fopen(path,"r");
    CHECK(fp && fgets(header,sizeof header,fp));
    record row;
    row.count=split(header,row.names);
    unsigned count=0;
    while (fgets(line,sizeof line,fp)) {
        ++count;
        CHECK(split(line,row.values)==row.count);
#define FIELD(k) number(get(&row,#k))
        double channels=FIELD(channels), frames=FIELD(frames), calls=FIELD(calls);
        CHECK(channels>0 && frames>0 && calls>0);
        double inputs=frames*calls, outputs=ceil(inputs*147/160);
        double rate=channels*FIELD(wall_x_realtime)*(async ? .0441 : .048*outputs/inputs);
        CHECK(fabs(rate-FIELD(wall_Msamples_s))<.0013);
        char key[128];
        const char *layout=async || lanes ? mode : get(&row,"layout");
        int n=snprintf(key,sizeof key,"%s/%s/%s/%g/%g/%g",get(&row,"quality"),get(&row,"kernel"),
                       layout,channels,frames,calls);
        CHECK(n>0 && n<(int)sizeof key);
        unsigned j=0;
        while (j<ngroups && strcmp(key,groups[j].key)) ++j;
        if (j==ngroups) {
            CHECK(j<sizeof groups/sizeof groups[0]);
            strcpy(groups[j].key,key);
            groups[ngroups++].checksum=FIELD(checksum);
        }
        CHECK(fabs(groups[j].checksum-FIELD(checksum))<1e-5);
        if (lanes) continue;
        CHECK(FIELD(p50_ns)<=FIELD(p99_ns) && FIELD(p99_ns)<=FIELD(max_ns));
        CHECK(FIELD(dispatched)==FIELD(used)+FIELD(recomputed));
        CHECK(FIELD(used_samples)<=FIELD(offered_samples));
        if (async) {
            CHECK(FIELD(xruns)==0 && FIELD(fractional_calls)>=calls*.99);
        } else {
            CHECK(!strcmp(get(&row,"mode"),mode));
            CHECK(FIELD(taps)==(!strcmp(get(&row,"quality"),"fast") ? 64 : 144));
            CHECK(FIELD(p99_ns)<=FIELD(p999_ns) && FIELD(p999_ns)<=FIELD(max_ns));
            CHECK(FIELD(compute_overruns)<=FIELD(deadline_misses) && FIELD(deadline_misses)<=calls);
            CHECK(FIELD(release_to_done_max_ns)>=FIELD(max_ns));
            CHECK(FIELD(used)<=FIELD(used_samples) && FIELD(offered_samples)<=outputs*channels);
            if (FIELD(threads)==1) CHECK(!FIELD(dispatched) && !FIELD(busy));
        }
#undef FIELD
    }
    CHECK(feof(fp) && count==expected);
    fclose(fp);
    printf("PASS archived %s benchmarks (%u records)\n",mode,count);
}

static void compare(const char *name) {
    char path[128],header[1024],left[1024],right[1024];
    snprintf(path,sizeof path,"results/%s.csv",name);
    FILE *ref=fopen(path,"r");
    snprintf(path,sizeof path,"build/%s.csv",name);
    FILE *actual=fopen(path,"r");
    CHECK(ref && actual);
    CHECK(fgets(header,sizeof header,ref) && fgets(right,sizeof right,actual));
    CHECK(!strcmp(header,right));
    unsigned rows=0;
    while (fgets(left,sizeof left,ref)) {
        CHECK(fgets(right,sizeof right,actual));
        char labels[sizeof header];
        strcpy(labels,header);
        char *h,*l,*r;
        char *key=strtok_r(labels,",\r\n",&h);
        char *x=strtok_r(left,",\r\n",&l);
        char *y=strtok_r(right,",\r\n",&r);
        ++rows;
        while (key) {
            CHECK(x && y);
            int matches;
            if (!strcmp(key,"case") || !strcmp(key,"state")) matches=!strcmp(x,y);
            else if (!strcmp(key,"bytes")) matches=number(y)>0;
            else {
                /* Different SIMD accumulators can shift a measured phase. */
                double tolerance=!strcmp(key,"max_phase_time_error_us") ? .2 : .00015;
                matches=fabs(number(x)-number(y))<tolerance;
            }
            if (!matches) {
                fprintf(stderr,"%s row %u, %s expected %s, observed %s\n",name,rows,key,x,y);
                exit(1);
            }
            key=strtok_r(NULL,",\r\n",&h);
            x=strtok_r(NULL,",\r\n",&l);
            y=strtok_r(NULL,",\r\n",&r);
        }
        CHECK(!x && !y);
    }
    CHECK(rows && feof(ref) && !fgets(right,sizeof right,actual) && feof(actual));
    fclose(ref);
    fclose(actual);
    printf("PASS %s (%u records)\n", name, rows);
}

/* Linearization for constant cadence and no saturation. Map the unit disk
   to the left half-plane using z=(1+s)/(1-s) and apply the cubic
   Routh-Hurwitz criterion. The characteristic polynomial in z is
   (z-1)^2*(z-1+a) + g*z*(kp*(z-1) + ki*dt*z), g=.048*dt*a.
   This check makes no stability claim for arbitrary arrival schedules. */
static void stability(void) {
    cl48_async_config cfg=cl48_async_defaults(2);
    for (unsigned m=1;m<=4096;m++) {
        double dt=m/44100.0, a=dt/(cfg.filter_s+dt), g=.048*dt*a;
        double c0=g*cfg.ki*dt, c1=g*2*cfg.kp+c0;
        double c2=4*a-c0, c3=4*(2-a)-c1;
        CHECK(c0>0 && c1>0 && c2>0 && c3>0 && c1*c2>c0*c3);
    }
    puts("PASS default linearized controller at each constant block size 1..4096");
}

int main(void) {
    stability();
    compare("clock_summary");
    compare("async");
    compare("replay");
    compare("replay_1024");
    benchmarks("burst",111);
    benchmarks("paced",7);
    benchmarks("dedicated",7);
    benchmarks("lanes",18);
    benchmarks("async_bench",30);
    return 0;
}
