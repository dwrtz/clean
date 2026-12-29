#!/bin/sh
# Recompute both rounds from their own binary hashes and samples.
set -eu
export LC_ALL=C
root=lab/steal
for dir in "$root/eager" "$root"; do
    awk '{n[$2]++} END {
        split("cpu.csv pairs.csv binaries.sha256 mixed.csv skew.csv handoffs.csv grep.csv",f)
        for (i in f) if (n[f[i]]!=1) exit 1
    }' "$dir/manifest.sha256"
    sh lab/threshold.sh "$dir"
    sh lab/replay-tree.sh "$dir"
    build/measure --report-mixed <"$dir/mixed.csv"
    build/measure --report-skew <"$dir/skew.csv"
    build/tune-replay report cgrep holdout <"$dir/grep.csv"
    awk -F, '
        BEGIN {split("compiler rare tiny_files mixed_count mixed_lines skew_count skew_lines",id," ")}
        NR>1 {
            i=1+int((NR-2)/9)
            if (NF!=6 || $1!=id[i] || $2!=(NR-2)%9 || $3*5>$4 ||
                $5>$6 || $6>4*$5 || $6>$4) exit 1
            files[i]+=$6
        }
        END {
            if (NR!=64) exit 1
            for (i=1;i<=7;i++) printf "%s mean files taken by peers %.1f\n",id[i],files[i]/9
        }
    ' "$dir/handoffs.csv"
done
awk '{n[$2]++} END {
    if (n["profile.csv"]!=1 || n["simd.csv"]!=1 || n["simd.sha256"]!=1 ||
        n["eager/manifest.sha256"]!=1) exit 1
}' "$root/manifest.sha256"
echo "Development pilot, eight versus sixteen regions"
build/tune-replay report cgrep holdout <"$root/simd.csv"
awk -F, '
    function median(a,    i,j,x) {
        for (i=2;i<=9;i++) {
            x=a[i]
            for (j=i;j>1 && a[j-1]>x;j--) a[j]=a[j-1]
            a[j]=x
        }
        return a[5]
    }
    BEGIN {split("compiler rare tiny_files",id," ")}
    NR>1 {
        i=1+int((NR-2)/9)
        j=1+(NR-2)%9
        if (NF!=21 || $1!=id[i] || $2!=j-1 || $4<=0) exit 1
        input=$6+$8+$10+$12+$14
        if (input+$16+$18+$20+$21!=$4) exit 1
        systemTime[j]=100*input/$4
        reads[j]=100*$10/$4
        if (j==9) printf "%s median input %.2f%%, read %.2f%%\n",$1,median(systemTime),median(reads)
    }
    END {if (NR!=28) exit 1}
' "$root/profile.csv"
