"""Repeat the placement controls on the original (public) lib_count input."""
import json
import os
import random
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
from diagnose import ARGS, BLOOD, ROUNDS, digest


def measure(folder, before):
    layout = folder / "layout.json"
    binaries = json.loads(layout.read_text())["binaries"]
    bins = {name: folder / name for name in binaries}
    bins.update(previous=before, compact=BLOOD / "build/cgrep")
    path = BLOOD / "build/independent/Packages"
    rg = Path(shutil.which("rg"))
    ref = subprocess.check_output([rg, *ARGS[1:], path])
    results = dict(input=digest(path), layout=digest(layout), count=int(ref),
                   script=digest(Path(__file__)), rg=digest(rg), rows=[])
    for name, binary in bins.items():
        if digest(binary) != binaries[name] or subprocess.check_output([binary, *ARGS, path]) != ref:
            raise ValueError(name)
    rng = random.Random(21483)
    for i in range(ROUNDS):
        if i % len(bins) == 0:
            order = list(bins)
            rng.shuffle(order)
        ns = {}
        for name in order:
            start = time.perf_counter_ns()
            result = subprocess.check_output([bins[name], *ARGS, path])
            ns[name] = time.perf_counter_ns() - start
            if result != ref:
                raise ValueError(name)
        results["rows"].append(dict(order=order, ns=ns))
        order = order[1:] + order[:1]
    if digest(path) != results["input"] or binaries != {k: digest(p) for k, p in bins.items()}:
        raise ValueError("changed experiment")
    (folder / "original.json").write_text(json.dumps(results, indent=2) + "\n")
    for name in bins:
        ratios = [r["ns"]["compact"]/r["ns"][name] for r in results["rows"]]
        print(name, round(statistics.median(ratios), 4), sum(r > 1 for r in ratios))


if __name__ == "__main__":
    os.environ.pop("RIPGREP_CONFIG_PATH", None)
    os.environ["LC_ALL"] = "C"
    measure(Path(sys.argv[1]), Path(sys.argv[2]))
