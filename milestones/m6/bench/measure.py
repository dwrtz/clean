"""Paired, interleaved latency test of two audited implementations on Linux."""
import hashlib
import json
import os
from pathlib import Path
import random
import re
import statistics as st
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RUNS, WARMUP, COUNT = 30, 4, 12_000_000
CAPS = (3, 4096, 4294967311)
SEED = 260612
ARMS = ("advance_mod", "advance_if")
HARNESS = ROOT/"bench/advance.c"
COUNTS = {c:COUNT for c in CAPS}
if sys.argv[1:] == ["--search"]:
    ARMS = ("linear", "binary")
    HARNESS = ROOT/"bench/search.c"
    CAPS = (8, 128, 4096)
    COUNTS = {8: 2**20, 128: 2**19, 4096: 2**18}
elif sys.argv[1:]:
    raise SystemExit("usage: measure.py [--search]")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def objects(directory):
    bins, info = {}, {}
    locks = set()
    for name in ARMS:
        path = ROOT/"evidence"/name
        obj = path/"unit.o"
        receipt = json.loads((path/"receipt.json").read_bytes())
        locks.add(receipt["contract"])
        if sha(obj) != receipt["artifacts"]["unit.o"] or sha(obj) != receipt["annotations_erased_object"]:
            raise ValueError("object mismatch")
        bins[name] = directory/name
        subprocess.run(["gcc", "-std=c17", "-O3", "-fno-lto", HARNESS,
                        obj, "-o", bins[name]], check=True)
        asm = subprocess.check_output(["objdump", "-d", obj], text=True)
        text = subprocess.check_output(["size", "-A", obj], text=True)
        info[name] = dict(sha256=sha(obj), division_sites=len(re.findall(r"\bdiv[qwl]?\s",asm)),
                          text_bytes=int(re.search(r"\.text\s+(\d+)", text)[1]))
    if len(locks) != 1:
        raise ValueError("contracts differ")
    return bins, info


def summary(blocks, count):
    ratios = [b[ARMS[0]] / b[ARMS[1]] for b in blocks]
    rng = random.Random(SEED + 1)
    boot = sorted(st.median(rng.choices(ratios, k=RUNS)) for _ in range(10000))
    by_order = {a:st.median(r for r,b in zip(ratios,blocks) if b['first']==a) for a in ARMS}
    return dict(median_ns={a:st.median(b[a] for b in blocks)/count for a in ARMS},
                paired_median_ratio=st.median(ratios), interval=[boot[249],boot[9749]],
                first_half=st.median(ratios[:RUNS//2]), second_half=st.median(ratios[RUNS//2:]),
                ratios_by_first=by_order, shortest_ms=min(b[a] for b in blocks for a in ARMS)/1e6)


def main():
    cpu = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    model = re.search(r"model name\s+: (.*)", Path("/proc/cpuinfo").read_text())[1]
    rng = random.Random(SEED)
    data = dict(cpu=cpu, model=model, seed=SEED, iterations=COUNTS if ARMS[0]=="linear" else COUNT, warmup_pairs=WARMUP,
                measured_pairs=RUNS, harness=sha(HARNESS), timings_ns={})
    with tempfile.TemporaryDirectory() as d:
        bins, data["objects"] = objects(Path(d))
        order = {}
        for c in CAPS:
            order[c] = [0,1]*((RUNS+WARMUP)//2)
            seq = order[c][WARMUP:]
            rng.shuffle(seq)
            order[c][WARMUP:] = seq
            data['timings_ns'][str(c)] = []
        for k in range(WARMUP + RUNS):
            for c in rng.sample(CAPS, len(CAPS)):
                arms = ARMS[::-1] if order[c][k] else ARMS
                pair = {"first":arms[0]}
                for a in arms:
                    pair[a] = int(subprocess.check_output([bins[a],str(COUNTS[c]),str(c)]))
                if k >= WARMUP:
                    data['timings_ns'][str(c)].append(pair)
        data["summary"] = {c:summary(v, COUNTS[int(c)]) for c,v in data["timings_ns"].items()}
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
