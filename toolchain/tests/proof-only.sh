#!/bin/sh
# Test guard around the real proof checker. No project generators in Lean.
for arg do
    case "$arg" in
        --run|--run=*) echo "Unexpected Lean program in bootstrap" >&2; exit 1 ;;
    esac
done
exec "$PROVER" "$@"
