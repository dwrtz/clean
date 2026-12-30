#!/bin/sh
# Check one complete archive. Never mix pairs or diagnostics collected
# against a different release with the challenge results.
set -eu
export LC_ALL=C
dir=${1:?provide a stream comparison directory}
awk '
    {n[$2]++}
    /^.*  repeat\// {split($2,part,"/"); paths["repeat/" part[2] "/"]=1}
    END {
        split("cpu.csv tools.sha256 read.csv controls.csv counts.csv", files)
        for (f in files) if (n[files[f]]!=1) exit 1
        split("cgrep stream tree", suites)
        split("host.txt binaries.sha256 pairs.csv cpu.csv", files)
        paths[""]=1
        for (p in paths) for (s in suites) for (f in files)
            if (n[p suites[s] "/" files[f]]!=1) exit 1
    }
' "$dir/manifest.sha256"
sh lab/threshold.sh "$dir"
sh lab/cpu.sh report "$dir"
holdouts() {
    for suite in cgrep stream tree; do
        cmp "$dir/cgrep/binaries.sha256" "$1/$suite/binaries.sha256"
        awk -v name="$suite" -v pin="$2" '
            NR==FNR {
                if ($1=="Cpus_allowed_list:") mask=$2
                next
            }
            $1=="Cpus_allowed_list:" { mode=$2 }
            $1=="Single-threaded" { child=$4 }
            $1=="Holdout" { suite=$2 }
            END {
                if (mask=="" || mode!=mask || suite!=name ||
                    (suite=="tree" ? child!="" : child!=pin)) exit 1
            }
        ' "$dir/host.txt" "$1/$suite/host.txt"
        echo "Holdout $suite in $1"
        "${STREAM_REPLAY:-build/tune-replay}" report "$suite" holdout <"$1/$suite/pairs.csv"
        sh lab/cpu.sh report "$1/$suite"
    done
}
holdouts "$dir" "$(awk '/^Single-threaded child CPU/ {print $4}' "$dir/host.txt")"
for path in "$dir"/repeat/*; do
    test -d "$path" || continue
    grep -Fq "  repeat/${path##*/}/" "$dir/manifest.sha256"
    holdouts "$path" "${path##*/}"
done
awk '
    FILENAME==ARGV[1] && length($1)==64 { measured[$2]=$1; next }
    FILENAME==ARGV[2] { pair[$2]=$1; next }
    FILENAME==ARGV[3] { sub(/^\.\.\//,"",$2); control[$2]=$1 }
    END {
        if (length(measured["before/cgrep"])!=64 ||
            pair["previous"]!=measured["before/cgrep"] ||
            pair["candidate"]!=measured["cgrep"] ||
            control["previous"]!=pair["previous"]) exit 1
        split("cgrep upstream/bgrep bin/rg", names)
        for (i in names) if (control[names[i]]!=measured[names[i]]) exit 1
    }
' "$dir/host.txt" "$dir/cgrep/binaries.sha256" "$dir/tools.sha256"
awk -f lab/diagnose.awk "$dir/read.csv" "$dir/counts.csv" "$dir/controls.csv"
