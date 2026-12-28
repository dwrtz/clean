/* C port of the three CLI-suite-v3 data files in
   anomalyco/blood, apps/bdev/bench/cli/corpus.blood. See LICENSE.corpus. */
#include <sys/stat.h>
#include <stdio.h>
#include <stdlib.h>

struct stream { unsigned a,b; };

static unsigned next(struct stream *s) {
    s->a=(s->a*251+11)%32749;
    s->b=(s->b*241+7)%32719;
    return s->a*32719+s->b;
}

static FILE *create(const char *name) {
    FILE *out=fopen(name,"wb");
    if (!out) { perror(name); exit(1); }
    return out;
}

static void finish(FILE *out) {
    if (ferror(out) || fclose(out)) { fputs("cannot save corpus\n",stderr); exit(1); }
}

static void logs(void) {
    struct stream s={7,11};
    const char *words[]={"alpha","beta","gamma","delta","epsilon","zeta","eta","theta",
                         "iota","kappa","lambda","mu"};
    const char *levels[]={"ERROR","WARN","DEBUG","INFO"};
    FILE *f=create("log50m.txt");
    for (unsigned i=0;i<500000;i++) {
        unsigned r=next(&s);
        fprintf(f,"2026-12-10T12:%02u:%02uZ level=%s svc=svc-%02u host=node-%03u "
                  "req=%07u ms=%03u trace=%08x msg=%s%s\n",
                (i/60)%60,i%60,levels[r%20<3 ? r%20 : 3],r%32,r%128,i,
                r%900+1,r,words[r%12],i%997==0 ? " NEEDLE_A" : "");
    }
    finish(f);
}

static void events(void) {
    struct stream s={23,17};
    const char *levels[]={"info","warn","error","debug"};
    FILE *lines=create("events.ndjson"), *array=create("array15m.json");
    fputc('[',array);
    for (unsigned i=1;i<=100000;i++) {
        unsigned r=next(&s),code=r%10==0 ? 500 : r%5==0 ? 404 : 200;
        char buf[224];
        int n=snprintf(buf,sizeof buf,"{\"id\":%u,\"level\":\"%s\",\"status\":%u,\"ms\":%u,"
                       "\"user\":\"u%05u\",\"path\":\"/api/v1/items/%u\",\"shard\":%u,"
                       "\"ok\":%s,\"message\":\"request %u completed\"}",
                       i,levels[r%4],code,r%900+1,r%99999,r%5000,r%64,code==200 ? "true" : "false",i);
        if (n<0 || (size_t)n>=sizeof buf) exit(1);
        if (i>1) fputc(',',array);
        fputs(buf,array);
        fputs(buf,lines);
        fputc('\n',lines);
    }
    fputs("]\n",array);
    finish(lines);
    finish(array);
}

static void tree(void) {
    char dir[32],path[64];
    if (mkdir("tree",0755)) { perror("tree"); exit(1); }
    for (unsigned d=0;d<100;d++) {
        snprintf(dir,sizeof dir,"tree/d%02u",d);
        if (mkdir(dir,0755)) { perror(dir); exit(1); }
        for (unsigned f=0;f<100;f++) {
            unsigned i=d*100+f;
            const char *ext=f%10<=3 ? "log" : f%10<=6 ? "txt" : f%10<=8 ? "blood" : "json";
            snprintf(path,sizeof path,"%s/file_%03u.%s",dir,f,ext);
            FILE *out=create(path);
            if (i%37==0) fprintf(out,"alpha beta gamma\nNEEDLE_A file %u\n",i);
            else fprintf(out,"alpha beta gamma delta %u\n",i);
            finish(out);
        }
    }
}

int main(void) {
    tree();
    logs();
    events();
    return 0;
}
