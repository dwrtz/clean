"""Reconstruct the exploratory, unverified prototypes. Never use holdout data here."""
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from trial import ARCHIVE, BLOOD, FLAGS, REPLAY, SRC, check, digest, read, run, score
from screen import proposal

ORDER = ("dup", "path", "batch", "read", "both", "bulk", "sizes", "pack", "combine", "vector", "bigvec")


def replay(out, compile_native=False):
    record = read(out / "exploration/inventory.json")
    check(set(record) == set(ORDER), "different exploration list")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "source"
        if compile_native:
            shutil.copytree(SRC, src)
        else:
            src.mkdir()
        base = BLOOD / "tree.h"
        tree = src / "tree.h"
        shutil.copyfile(base, tree)
        proposal(src, "shared")
        parents = {"stock": base.read_bytes(), "shared": tree.read_bytes()}
        for key in ORDER:
            data = record[key]
            check(("binary" in data) == (key != "bulk"), "changed binary inventory " + key)
            tree.write_bytes(parents[data["parent"]])
            patch = out / "exploration" / (key + ".patch")
            run(src, "patch", "-s", "-F", "0", "-i", patch, "tree.h")
            csv = patch.with_suffix(".csv")
            check(digest(tree) == data["source"] and digest(csv) == data["timings"],
                  "wrong exploratory source or timing " + key)
            parents[key] = tree.read_bytes()
            result = score(REPLAY, "screen", csv)
            print(f"{key:9} {result['wall']:.4f}x wall {result['cpu']:.4f}x CPU {result['wins']:2}/24 wins")
            if compile_native:
                exe = root / (key + ".exe")
                run(root, "clang", *FLAGS, "-I" + str(SRC.parent), "source/g3.c", "-pthread", "-o", exe)
                if "binary" in data:
                    check(digest(exe) == data["binary"], "different binary " + key)
                else:
                    print("Reconstructed", key, digest(exe), "(original digest unavailable)")


if __name__ == "__main__":
    replay(ARCHIVE, compile_native=True)
