/* Same fresh-process sampler and verified vote as the public tuner. */
#define main original_tuner
#include "../../../tune/loop.c"
#undef main

static const struct workload cases[2][2][NCASE]={
    {
        {
            {"dev_names",GREP,{"-j1","-c","Package: lib.*dev",PKG}},
            {"arch_count",GREP,{"-j1","-c","Architecture: ",PKG}},
            {"description",GREP,{"-j1","-c","Description: .*library",PKG}},
            {"absent_lines",GREP,{"-j1","-c","Version: 1",PKG}}
        },
        {
            {"big_packages",JQ,{"-r",".[] | select(.bytes >= 1048576) | .name","independent/packages.json"}},
            {"package_fields",JQ,{"-c","select(.bytes >= 65536) | {name, section, bytes}",STREAM}},
            {"slow_nodes",JQ,{"-r","select(.latency >= 975) | .node",SENSORS}},
            {"json_select",JQ,{"-c","select(.status >= 400) | {id, level, ms}","corpus/events.ndjson"}}
        }
    },
    {
        {
            {"sparse",GREP,{"-j1","-c","Service: api.*done","sparse.txt"}},
            {"dense",GREP,{"-j1","-c","Heading: ","dense.txt"}},
            {"repeat",GREP,{"-j1","-c","abababa.*aba","repeat.txt"}},
            {"long",GREP,{"-j1","-c","Filter payload","long.txt"}}
        },
        {
            {"selected",JQ,{"-r",".[] | select(.score >= 900) | .title","selected.json"}},
            {"fields",JQ,{"-c","select(.depth >= 32) | {title, seq, depth}","fields.ndjson"}},
            {"latency",JQ,{"-r","select(.delay >= 495) | .id","latency.ndjson"}},
            {"levels",JQ,{"-r",".level","levels.ndjson"}}
        }
    }
};

int main(int argc,char **argv) {
    require(argc>=4,"mode phase tool [paths]");
    int final=!strcmp(argv[2],"final"), jq=!strcmp(argv[3],"cjq");
    require((final || !strcmp(argv[2],"screen")) && (jq || !strcmp(argv[3],"cgrep")),"phase/tool");
    const struct workload *w=cases[final][jq];
    int n=final ? HOLDOUT : SCREEN;
    if (!strcmp(argv[1],"ref") && argc==6) prepare(w,argv[4],argv[5],0);
    else if (!strcmp(argv[1],"run") && argc==7) sample(w,n,argv[4],argv[5],argv[6]);
    else if (!strcmp(argv[1],"counters") && !final && argc==6) {
        for (int i=0;i<NCASE;i++) {
            struct observation ref=execute(&w[i],argv[4],0,reference);
            for (int r=0;r<5;r++) {
                fprintf(stderr,"%s,%d,",w[i].id,r);
                struct observation obs=execute(&w[i],argv[5],1,observed);
                require(obs.bytes==ref.bytes && !memcmp(observed,reference,obs.bytes),"counter parity");
            }
        }
    }
    else if (!strcmp(argv[1],"judge") && argc==4) judge(w,n,1);
    else require(0,"command");
    return 0;
}
