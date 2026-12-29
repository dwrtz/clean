# Supplement to the original per-query gate. Reject truncated, reordered
# or inconsistent rounds before computing medians of total elapsed times.
BEGIN {
    FS=","
    split("packages edge log",workload," ")
    split("separate grouped blood",label," ")
}
function bad() { print "invalid grouped sample on line",NR >"/dev/stderr"; failed=1; exit 2 }
NR==1 {
    if ($0!="workload,round,position,tool,wall_ns,cpu_us,bytes") bad()
    next
}
{
    n=NR-2
    id=1+int(n/36)
    round=int(n/3)%12
    pos=n%3
    tool=1+(round+(round%2 ? 2*pos : pos))%3
    if (NF!=7 || id>3 || $1!=workload[id] || $2!=round || $3!=pos ||
        $2!~/^[0-9]+$/ || $3!~/^[0-9]+$/ || $4!=label[tool] ||
        $5!~/^[1-9][0-9]*$/ || $6!~/^[1-9][0-9]*$/ || $7!~/^[1-9][0-9]*$/ ||
        (bytes[id] && bytes[id]!=$7)) bad()
    bytes[id]=$7
    time[id,tool,round]=$5+0
    i=round
    while(i>0 && sorted[id,tool,i-1]>$5+0) {
        sorted[id,tool,i]=sorted[id,tool,i-1]
        --i
    }
    sorted[id,tool,i]=$5+0
}
function median(id,t) { return (sorted[id,t,5]+sorted[id,t,6])/2e6 }
END {
    if(failed) exit 2
    if(NR!=109) bad()
    print "Same-file count totals (ms), separate tasks run sequentially"
    print "group      separate   grouped     Blood    vs own  vs Blood  wins vs Blood"
    for(j=1;j<=3;++j) {
        a=median(j,1); b=median(j,2); c=median(j,3)
        wins=0
        for(i=0;i<12;++i) wins+=time[j,2,i]<time[j,3,i]
        printf "%-9s%10.3f%10.3f%10.3f%9.3fx%9.3fx%5d/12\n",workload[j],a,b,c,a/b,c/b,wins
    }
}
