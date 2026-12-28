generation() (
    file=$BGREP_CACHE_DIR/fragments-$(stat -c '%d-%i' "$1").v2.bin
    test "$(head -c8 "$file")" = TFRGBGC2
    # Three LE u32s at offset 32 on this Linux x86-64 benchmark.
    expected_rows=$2 expected_slots=$3
    set -- $(od -An -tu4 -j32 -N12 "$file")
    test "$1" -eq "$expected_rows" && test "$3" -eq "$expected_slots" || {
        echo "Incomplete Blood cache $file ($1 rows, $3 slots)" >&2
        exit 1
    }
    printf '%s,%s,%s\n' "$(stat -c %s "$file")" "$1" "$3"
)
