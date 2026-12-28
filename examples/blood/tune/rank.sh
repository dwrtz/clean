# Keep enumeration, the training ranking and the tie break identical on replay.
plans() {
    case "$1-$TUNE_SET" in
        cgrep-initial|cgrep-latest|cjq-initial) echo '0 1 2 3' ;;
        cjq-latest) echo '4 5 6 7' ;;
        *) exit 2 ;;
    esac
}
recipes() {
    for n in $(plans "$1"); do
        for mode in o3 unroll pgo; do echo "$n-$mode"; done
    done
}

rank() {
    # Keep identical rebuilds as screen controls, never as challengers.
    sort -k2,2nr -k3,3nr -k1,1 "$1" |
        awk -v name="$tool" -v k="$2" '
            NR == FNR { digest[$2] = $1; next }
            digest[name "-base"] && digest[name "-" $1] &&
            digest[name "-" $1] != digest[name "-base"] && found < k {
                print $1
                ++found
            }
            END { if (found != k) exit 1 }
        ' "$res/binaries.sha256" -
}
