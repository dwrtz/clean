#!/bin/sh
# Linux CPU counters are coarse. Snapshot between commands and keep the
# raw ticks. Never subtract a VM-wide estimate from a process timing.
set -eu
export LC_ALL=C
case "${1:-}" in
    start|process|bbench|sample)
        awk -v stage="$1" '
            BEGIN { if (stage=="start") print "stage,cpu,total_ticks,steal_ticks" }
            $1 ~ /^cpu[0-9]*$/ {
                if (NF<9) exit 1
                # guest and guest_nice are already included in user and nice.
                total=0
                for (i=2;i<=9;i++) total+=$i
                printf "%s,%s,%.0f,%.0f\n",stage,$1,total,$9
                if ($1=="cpu") found=1
            }
            END { if (!found) exit 1 }
        ' /proc/stat
        exit ;;
    report)
        case "$#" in
            2) csv=$2/cpu.csv host=$2/host.txt ;;
            3) csv=$2 host=$3 ;;
            *) exit 2 ;;
        esac ;;
    *) echo 'usage: sh lab/cpu.sh start|process|bbench|sample|report DIR|report CSV HOST' >&2; exit 2 ;;
esac

# A tree-only holdout has no pinned child. For mixed suites the pinned
# CPU fraction covers the entire interval, including unpinned tree work.
awk '
    NR==FNR {
        if (/^Single-threaded child CPU [0-9]+$/) pin="cpu" ($4+0)
        if (/^Cpus_allowed_list:/) mask=$2
        next
    }
    FNR==1 {
        if ($0!="stage,cpu,total_ticks,steal_ticks" || mask=="") exit 1
        FS=","
        next
    }
    {
        if (NF!=4 || $2!~/^cpu[0-9]*$/ || $3!~/^[0-9]+$/ || $4!~/^[0-9]+$/ ||
            $4>$3 || seen[$1,$2]++) exit 1
        if ($1!=stage[n]) stage[++n]=$1
        total[n,$2]=$3
        steal[n,$2]=$4
    }
    function fraction(i,c,    ticks,lost) {
        if (!((i-1,c) in total) || !((i,c) in total)) exit 1
        ticks=total[i,c]-total[i-1,c]
        lost=steal[i,c]-steal[i-1,c]
        if (ticks<=0 || lost<0 || lost>ticks) exit 1
        return sprintf("%s %.0f/%.0f (%.2f%%)",c,lost,ticks,100*lost/ticks)
    }
    END {
        if (stage[1]!="start" || !((n==3 && stage[2]=="process" && stage[3]=="bbench") ||
                                    (n==2 && stage[2]=="sample"))) exit 1
        print "CPU mask",mask,"(steal ticks / total ticks)"
        for (i=2;i<=n;i++) {
            line=stage[i] "  " fraction(i,"cpu")
            if (pin) line=line "  " fraction(i,pin)
            print line
        }
    }
' "$host" "$csv"
