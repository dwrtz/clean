"""Confirm a frozen dispatch rule against both direct methods, using new queries."""
import hashlib
import itertools
import json
import os
from pathlib import Path
from random import Random
import re
from statistics import median
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parents[1]
ARMS = ("linear", "binary", "hybrid")
COUNTS = {4:2**21, 8:2**21, 16:2**20, 32:2**20, 64:2**20, 128:2**19, 256:2**19, 4096:2**18}
SEED = 49019
WARMUP = 4
BLOCKS = 30
if sys.argv[1:] == ["--confirm"]:
    ARMS = ("linear", "binary", "hybrid", "tuned")
    SEED = 893177
    BLOCKS = 24
    COUNTS.update({4:2**22, 12:2**21, 16:2**21, 48:2**20, 96:2**20})
elif sys.argv[1:]:
    raise SystemExit("usage: holdout.py [--confirm]")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def summarize(pairs, reps):
    medians = {a:median(p[a] for p in pairs)/reps for a in ARMS}
    ratios = {}
    for a in ARMS[:-1]:
        obs = [b[a]/b[ARMS[-1]] for b in pairs]
        rng = Random(7531)
        bs = sorted(median(rng.choices(obs,k=len(obs))) for _ in range(10000))
        ratios[a] = dict(ratio=median(obs), interval=[bs[249],bs[9749]],
                         halves=[median(obs[:BLOCKS//2]),median(obs[BLOCKS//2:])])
    return {"ns":medians, "relative_to_"+ARMS[-1]:ratios,
            "shortest_ms":min(b[a] for a in ARMS for b in pairs)/1e6}


def main():
    cpu = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    rng = Random(SEED)
    # Retain the exact pilot harness. Change only the deterministic query seed.
    source = (ROOT/"bench/search.c").read_bytes()
    if source.count(b"= 6101;") != 1:
        raise ValueError("unexpected benchmark source")
    alt = source.replace(b"= 6101;", f"= {SEED};".encode())
    model = re.search(r"model name\s+: (.*)", Path("/proc/cpuinfo").read_text())[1]
    metadata = dict(cpu=cpu, model=model, query_seed=SEED, iterations=COUNTS,
                    warmups=WARMUP, blocks=BLOCKS, harness=sha(alt), objects={})
    trials = {n:[] for n in COUNTS}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path/"query.c").write_bytes(alt)
        locks = set()
        for arm in ARMS:
            d = ROOT/"evidence"/arm
            receipt = json.loads((d/"receipt.json").read_text())
            obj = d/"unit.o"
            digest = sha(obj.read_bytes())
            if digest != receipt["artifacts"]["unit.o"] or digest != receipt["annotations_erased_object"]:
                raise ValueError("object identity")
            metadata["objects"][arm] = digest
            locks.add(receipt["contract"])
            subprocess.run(["gcc","-O3","-std=c17","-fno-lto",path/"query.c",obj,"-o",path/arm],check=True)
        if len(locks) != 1:
            raise ValueError("contracts differ")
        orders = {}
        for n in COUNTS:
            perms = list(itertools.permutations(ARMS))
            measured = perms*(BLOCKS//len(perms))
            rng.shuffle(measured)
            orders[n] = [rng.sample(ARMS,len(ARMS)) for _ in range(WARMUP)] + measured
        for j in range(WARMUP+BLOCKS):
            for n in rng.sample(list(COUNTS),len(COUNTS)):
                record = {"order":orders[n][j]}
                for a in orders[n][j]:
                    record[a] = int(subprocess.check_output([path/a,str(COUNTS[n]),str(n)]))
                if j >= WARMUP:
                    trials[n].append(record)
    metadata["timings_ns"] = trials
    metadata["summary"] = {n:summarize(v,COUNTS[n]) for n,v in trials.items()}
    print(json.dumps(metadata,indent=2))


if __name__ == "__main__":
    main()
