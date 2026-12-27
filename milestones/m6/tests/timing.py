"""Recompute summaries from the recorded trials, without retiming the machine."""
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]


def check(ok):
    if not ok:
        raise ValueError("timing evidence mismatch")


def main():
    for name, script, args in [("timing","measure",[]), ("search","measure",["--search"]),
                               ("holdout","holdout",[]), ("confirmation","holdout",["--confirm"])]:
        d = json.loads((ROOT/"evidence"/(name+".json")).read_text())
        sys.argv = [script, *args]
        cfg = runpy.run_path(str(ROOT/"bench"/(script+".py")))
        arms = cfg["ARMS"]
        paired = len(arms)==2
        count = cfg["RUNS" if paired else "BLOCKS"]
        harness = (ROOT/"bench"/("advance.c" if name=="timing" else "search.c")).read_bytes()
        if not paired:
            check(d["query_seed"] == cfg["SEED"])
            harness = harness.replace(b"= 6101;", f"= {d['query_seed']};".encode())
        check(hashlib.sha256(harness).hexdigest() == d["harness"])
        for a in arms:
            digest = hashlib.sha256((ROOT/"evidence"/a/"unit.o").read_bytes()).hexdigest()
            check(digest == (d["objects"][a]["sha256"] if paired else d["objects"][a]))
        check(set(map(int,d["timings_ns"])) == set(cfg["COUNTS"]))
        for n, rows in d["timings_ns"].items():
            reps = cfg["COUNTS"][int(n)]
            check((d["iterations"][n] if isinstance(d["iterations"],dict) else d["iterations"]) == reps)
            check(len(rows) == count and all(b[a] > 0 for b in rows for a in arms))
            if paired:
                check(Counter(b['first'] for b in rows) == Counter({a:count//2 for a in arms}))
            else:
                perms = list(itertools.permutations(arms))
                check(Counter(tuple(b["order"]) for b in rows) == Counter(perms*(count//len(perms))))
            check(cfg["summary" if paired else "summarize"](rows,reps) == d["summary"][n])
        print(name, "timing summaries reproduced")


if __name__ == "__main__":
    main()
