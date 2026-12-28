# Run after measure --report has validated the raw records. Equal weight
# per workload. Use unrounded medians from the 16- or 48-round run.
BEGIN { FS=","; middle=diagnostic ? 24 : 8 }
NR==1 { next }
{
    if ($1!=last) { name[++count]=$1; last=$1 }
    if (!diagnostic && ($4=="blood" || $4=="after")) paired[$1,$2,$4]=$5+0
    k=$1 SUBSEP $4
    j=++n[k]
    while (j>1 && t[k,j-1]>$5+0) { t[k,j]=t[k,j-1]; j-- }
    t[k,j]=$5+0
}
function med(id,tool, k) {
    k=id SUBSEP tool
    return (t[k,middle]+t[k,middle+1])/2
}
function group(label,lo,hi, i,id,r,a,b,c,w,bloodWins,j,pairWins) {
    for (i=lo;i<=hi;i++) {
        id=name[i]
        r=med(id,"before") / med(id,"after")
        w+=r>1
        a+=log(r)
        bloodWins+=med(id,"blood")>med(id,"after")
        for (j=0;j<16;j++) pairWins+=paired[id,j,"blood"]>paired[id,j,"after"]
        b+=log(med(id,"blood") / med(id,"after"))
        c+=log(med(id,"reference") / med(id,"after"))
    }
    r=hi-lo+1
    printf "%-16s %2d/%d improved  vs previous %.2fx  vs Blood %.2fx (%d/%d medians, %d/%d pairs)  vs rg/jq %.2fx\n",
           label,w,r,exp(a/r),exp(b/r),bloodWins,r,pairWins,r*16,exp(c/r)
}
END {
    if (diagnostic) {
        if (count!=5) exit 1
        print "48-round search diagnostic (ms, CLean variants only)"
        printf "%-16s %9s %9s %9s %12s\n","workload","before","after","split","suffix_only"
        for (i=1;i<=count;i++) {
            id=name[i]
            printf "%-16s %9.2f %9.2f %9.2f %12.2f\n",id,med(id,"before")/1e6,
                   med(id,"after")/1e6,med(id,"split")/1e6,med(id,"suffix_only")/1e6
        }
        exit
    }
    if (count!=20 || name[8]!="big_packages" || name[13]!="log_regex") exit 1
    print "Geometric means of elapsed-time ratios"
    group("New search",1,7)
    group("New JSON",8,12)
    group("All new",1,12)
    group("Original suite",13,20)
    group("All",1,20)
}
