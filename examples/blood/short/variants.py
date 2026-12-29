"""Materialize the controls for the NEON rewrite. Does not run any benchmark."""
from pathlib import Path
import sys


def variants(sparse):
    # No branch at all, or suppress the branch when w=1. All three
    # specializations present the same constant trip counts to Clang.
    start = sparse.index("        uint8x16_t any =")
    end = sparse.index("        uint64_t hits =", start)
    yield "packed", sparse[:start] + sparse[end:]
    yield "sparse", sparse
    yield "hybrid", sparse.replace("if (!pending", "if (w > 1 && !pending")
    # A single loop with the original runtime width, including the tail.
    generic = sparse[:sparse.index("static inline size_t count_short")]
    yield "dynamic", generic.replace("size_t short_scan(", "size_t count_short(")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 short/variants.py NEW_DIRECTORY")
    out = Path(sys.argv[1])
    out.mkdir()
    for name, code in variants(Path(__file__).with_name("sparse_neon.h").read_text()):
        (out / (name + ".h")).write_text(code)
