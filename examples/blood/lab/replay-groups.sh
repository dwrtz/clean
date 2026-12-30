#!/bin/sh
# Link the supplemental run and both holdouts to the direct comparison.
set -eu
export LC_ALL=C
dir=lab/grouped
sh lab/replay-native.sh "$dir" "$dir"
sh lab/replay-tree.sh "$dir"
build/tune-replay report cgrep holdout <"$dir/grep.csv"
awk '
    FILENAME==ARGV[1] { listed[$2]++; next }
    FILENAME==ARGV[2] { if (length($1)==64) hash[$2]=$1; next }
    { if (NF!=2 || length($1)!=64 || $1!~/^[0-9a-f]+$/ || seen[$2]++) exit 1
      if ($2!="groups" && hash[$2]!=$1) exit 1 }
    END {
        n=split("cpu.csv pairs.csv binaries.sha256 grep.csv tools.sha256 groups.csv equivalence.txt trace.csv",files)
        for(i=1;i<=n;i++) if(listed[files[i]]!=1) exit 1
        if (!seen["cgrep"] || !seen["upstream/bgrep"] || !seen["bin/rg"] || !seen["groups"]) exit 1
    }
' "$dir/manifest.sha256" "$dir/host.txt" "$dir/tools.sha256"
awk -f lab/groups.awk "$dir/groups.csv"
