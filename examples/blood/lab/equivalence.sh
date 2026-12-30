#!/bin/sh
# Compare complete release executables with the checked predicates replaced
# by the original C. All substitutions happen in a disposable build tree.
set -eu
export LC_ALL=C
root=$PWD
verified=$(realpath build/verified)
test -s "$verified/verified"
job=$(mktemp -d "$root/build/ab-equiv.XXXXXXXX")
trap 'rm -rf "$job"' EXIT
cd "$job"
mkdir -p build/verified
cp -R "$verified/source" build/verified/
(cd build/verified/source && sha256sum --quiet -c inputs.sha256)
for f in tune-loop corpus train review; do ln -s "$root/build/$f" build/; done

probe() {
    if test "$tool" = cgrep; then
        "$1" --strict-fast -j1 'ms=[89][0-9]{2}' input
    else
        "$1" --strict-fast -r '.[] | select(.v >= 8) | .id' input
    fi
}

"${HOST_CC:-gcc}" --version | head -1
for tool in cgrep cjq; do
    recipe=$(awk -v tool="$tool" '$1==tool {print $2}' "$root/tune/defaults")
    case "$tool" in
        cgrep)
            unit=Search
            source=search.c
            printf 'ms=800\nms=900\n' >input
            cp input expected
            printf 'ms=900\n' >changed
            ;;
        cjq)
            unit=Query
            source=query.c
            printf '[{"id":0,"v":7},{"id":1,"v":8},{"id":2,"v":9}]\n' >input
            printf '1\n2\n' >expected
            printf '0\n1\n2\n' >changed
            ;;
    esac
    original="$root/$source"
    checked="$verified/$unit/checked.c"
    cmp "$original" "$verified/$unit/input.c"
    cmp "$original" "build/verified/source/$source"
    mkdir "build/verified/$unit"
    include="build/verified/$unit/checked.c"
    # Each invocation creates its own profile from the same training
    # commands. The wrapper source and relative include paths stay fixed.
    for variant in checked original mutant; do
        case "$variant" in
            checked) cp "$checked" "$include" ;;
            original) cp "$original" "$include" ;;
            mutant)
                # Make one boundary observably different. If the build used
                # a stale include or executable the output check must fail.
                if test "$tool" = cgrep; then
                    sed 's/a - 56ULL/a - 57ULL/' "$original" >"$include"
                else
                    sed 's/x >= threshold/x + 1ULL >= threshold/' "$original" >"$include"
                fi
                ;;
        esac
        binary="$tool.$variant"
        sh "$root/tune/build.sh" "$tool" "$recipe" "$binary"
        probe "./$binary" >actual
        if test "$variant" = mutant; then cmp changed actual; else cmp expected actual; fi
        sha256sum "$binary"
    done
    cmp "$root/build/$tool" "$tool.checked"
    cmp "$tool.checked" "$tool.original"
    if cmp -s "$tool.checked" "$tool.mutant"; then exit 1; fi
    echo "$tool $recipe executable identical to release and handwritten build, mutation detected"
done
