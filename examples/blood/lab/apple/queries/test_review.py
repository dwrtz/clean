"""Changed candidates, votes or timings must not be rescued by refreshing a ledger."""
import contextlib
import io
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import query_evidence as review
from compiler import read, save, digest


def reject(root, reason, approved=False):
    (root / "manifest.sha256").write_text(review.ledger(root))
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            review.replay(root, approved)
    except ValueError as exc:
        if reason in str(exc):
            return
        raise
    raise AssertionError("accepted changed evidence")


def test():
    with tempfile.TemporaryDirectory() as d:
        root = Path(d) / "out"
        shutil.copytree(review.RESULTS, root)
        load = root / "preflight.txt"
        readings = load.read_text().splitlines()
        readings[-1] = "CPU usage: 30.0% user, 10.0% sys, 60.0% idle"
        load.write_text("\n".join(readings) + "\n")
        reject(root, "wrong load sequence")
        shutil.copyfile(review.RESULTS / load.name, load)
        trace = root / "host.csv"
        trace.write_text(trace.read_text().replace(",walk,", ",read,", 1))
        reject(root, "wrong filesystem mode")
        shutil.copyfile(review.RESULTS / trace.name, trace)
        src = root / "final/src/QueryG.h"
        src.write_text(src.read_text().replace("total++;", "total+=2;"))
        reject(root, "unreviewed archive", True)
        reject(root, "wrong header")
        shutil.copyfile(review.RESULTS / "final/src/QueryG.h", src)
        freeze = root / "freeze.json"
        result = root / "result.json"
        f = read(freeze)
        f["snapshot"]["binaries"]["cjq"] = "0"*64
        save(freeze, f)
        r = read(result)
        r["freeze"] = digest(freeze)
        save(result, r)
        reject(root, "different executable")
        shutil.copyfile(review.RESULTS / "freeze.json", freeze)
        r = read(review.RESULTS / "result.json")
        r["result"]["cgrep"]["decision"] = "KEEP"
        save(result, r)
        reject(root, "wrong vote")
        path = root / "final/cgrep.csv"
        lines = path.read_text().splitlines()
        # Make an arithmetically valid changed pair, then rehash it.
        fields = lines[1].split(",")
        fields[4] = str(2*int(fields[3]))
        lines[1] = ",".join(fields)
        path.write_text("\n".join(lines)+"\n")
        r = read(review.RESULTS / "result.json")
        r["result"]["cgrep"]["pairs"] = digest(path)
        save(result, r)
        reject(root, "wrong vote")
    print("Rejected changed preflight, filesystem order, C, binary, vote and paired timing")


if __name__ == "__main__":
    test()
