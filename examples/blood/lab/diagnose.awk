# Standalone diagnostics. These measurements never contribute to the gate.
BEGIN {
    FS=","
    split("independent/Packages independent/edge.log corpus/log50m.txt corpus/compiler",src," ")
    split("56634892 43264950 50347177 103357273",bytes," ")
    split("dev_names arch_count lib_count dense_count error_count log_count error_latency literal",task," ")
    split("before after blood reference",program," ")
    split("arch_count error_count literal compiler",paired," ")
    split("0 1 3 2",ord," ")
}
function bad() { print "invalid diagnostic row",FILENAME,FNR >"/dev/stderr"; failed=1; exit 2 }
function push(key,v,  i) {
    if (v !~ /^[0-9]+$/ || v<=0) bad()
    i=++size[key]
    while (i>1 && time[key,i-1]>v+0) { time[key,i]=time[key,i-1]; --i }
    time[key,i]=v+0
}
function median(key) {
    if (size[key]!=16) bad()
    return (time[key,8]+time[key,9])/2e6
}
FILENAME==ARGV[1] {
    if (FNR==1) {
        if ($0!="input,round,wall_ns,cpu_us,bytes") bad()
        next
    }
    r=int(n/4); i=1+(r+n)%4
    if (NF!=5 || $1!=src[i] || $2!=r || $5!=bytes[i] || r>=16) bad()
    push($1,$3)
    ++n
    next
}
FNR==1 {
    if ($0!="workload,round,position,tool,wall_ns,cpu_us,bytes") bad()
    next
}
{
    if (FILENAME==ARGV[3]) {
        r=int(c/4)%16; p=c%4
        t=(ord[p+1]+r+int(r/4))%4
        if (NF!=7 || $1!=paired[1+int(c/64)] || $2!=r || $3!=p ||
            $4!=(t ? program[1+t] : "read") || $7<=0) bad()
        key=$1 SUBSEP (t>0)
        if (key in lengths && $7!=lengths[key]) bad()
        lengths[key]=$7
        push("paired" SUBSEP $1 SUBSEP $4,$5)
        ++c
        next
    }
    r=int(m/4)%16; p=m%4
    if (NF!=7 || $1!=task[1+int(m/64)] || $2!=r || $3!=p ||
        $4!=program[1+(ord[p+1]+r+int(r/4))%4] || $7<=0) bad()
    if (m%64==0) output=$7
    if ($7!=output) bad()
    push($1 SUBSEP $4,$5)
    ++m
}
END {
    if (failed) exit 2
    if (n!=64 || m!=512 || c!=256) bad()
    print "Pinned input access only (ms)"
    for (i=1;i<=4;i++) printf "%-25s %9.3f\n",src[i],median(src[i])
    print "Paired pinned medians (ms)"
    print "workload               input     after     Blood  2x budget"
    for (i=1;i<=4;i++) {
        id=paired[i]
        k="paired" SUBSEP id SUBSEP
        measured=median(k "blood")
        printf "%-19s%9.3f %9.3f %9.3f %10.3f\n",id,median(k "read"),median(k "after"),measured,measured/2
    }
    print "Default parallelism, count medians (ms)"
    print "workload              before     after     Blood    vs Blood"
    for (i=1;i<=8;i++) {
        id=task[i]
        a=median(id SUBSEP "before"); b=median(id SUBSEP "after"); c=median(id SUBSEP "blood")
        printf "%-19s%9.3f %9.3f %9.3f %10.3fx\n",id,a,b,c,c/b
    }
}
