"""Time the two verified counter objects, keeping allocation inside each growth.
Run from clv7 with python3 -B bench/measure.py > evidence/timing.json.
Replay statistics with python3 -B bench/measure.py --check evidence/timing.json.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import random
import select
from statistics import median
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ARMS = ("loop", "counters")
CASES = {
    "in_place": (0, 2**21, 1),
    "grow_8": (8, 16384, 12),
    "grow_256": (256, 2048, 16),
    "grow_4096": (4096, 128, 16),
    "grow_65536": (65536, 8, 16),
}
FLAGS = ["-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
PAIRS, WARMUP, SEED, BOOT = 30, 4, 170241, 10000


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def command(*args):
    return sp.check_output(args, cwd=ROOT, text=True)


def build(tmp, arm):
    ev = Path("evidence")/arm
    proj = ROOT/"projects"/arm
    receipt = ROOT/ev/"receipt.json"
    meta = json.loads(receipt.read_bytes())
    for name, value in meta["inputs"].items():
        check(digest(proj/name) == value, f"stale project {arm}/{name}")
    check(digest(proj/"contract.lock") == meta["contract"], "changed contract")
    check(digest(ROOT/"authority.json") == meta["verifier"], "changed authority")
    objs = [ev/"unit.o", ev/"allocator.o"]
    for obj in objs:
        check(digest(ROOT/obj) == meta["artifacts"][obj.name], f"wrong object {obj}")
    link = ["gcc", *FLAGS, "bench/timing.c", *map(str, objs), "-o"]
    runner = tmp/arm
    command(*link, runner)
    def text_size(obj):
        return sum(int(s.split()[1]) for s in command("size", "-A", obj).splitlines()
                   if s.startswith(".text"))
    symbols = command("nm", "-S", "--defined-only", objs[0]).splitlines()
    bump = next(int(s.split()[1], 16) for s in symbols if s.endswith(" T bump"))
    return dict(receipt_sha256=digest(receipt), contract_sha256=meta["contract"],
                verifier_sha256=meta["verifier"], link=[*link, arm], runner_sha256=digest(runner),
                objects={p.name:digest(ROOT/p) for p in objs}, unit_text_bytes=text_size(objs[0]),
                allocator_text_bytes=text_size(objs[1]), bump_bytes=bump,
                disassembly=command("objdump", "-dr", "-M", "intel", "--disassemble=bump", objs[0]).splitlines())


def config():
    return dict(pairs=PAIRS, warmup_pairs=WARMUP, seed=SEED, resamples=BOOT,
                cases={k:dict(width=n or 256, calls_per_batch=c, batches=b)
                       for k,(n,c,b) in CASES.items()},
                driver_sha256=digest(Path(__file__)), harness_sha256=digest(ROOT/"bench/timing.c"))


def schedule():
    rng = random.Random(SEED)
    order = {}
    for k in CASES:
        seq = []
        for length in (WARMUP, PAIRS):
            half = list(ARMS) * (length//2)
            rng.shuffle(half)
            seq.extend(half)
        order[k] = seq
    for pair in range(-WARMUP, PAIRS):
        keys = list(CASES)
        rng.shuffle(keys)
        for name in keys:
            _, count, batches = CASES[name]
            yield dict(pair=pair, case=name, first=order[name][pair+WARMUP],
                       nonce=rng.randrange(1,2**32), calls=count*batches)


def collect(tmp, cpu):
    jobs, rows = {}, []
    try:
        for k in CASES:
            for arm in ARMS:
                jobs[k,arm] = sp.Popen([tmp/arm], cwd=tmp, stdin=sp.PIPE, stdout=sp.PIPE)
        for row in schedule():
            name = row["case"]
            for arm in (ARMS if row["first"] == ARMS[0] else ARMS[::-1]):
                job = jobs[name,arm]
                job.stdin.write((" ".join(map(str, (*CASES[name],row["nonce"])))+"\n").encode())
                job.stdin.flush()
                check(select.select([job.stdout],[],[],15)[0], "runner timeout")
                vals = list(map(int,job.stdout.readline(128).split()))
                check(len(vals)==4 and vals[:3]==[cpu,row["nonce"],row["calls"]], "invalid batch")
                row[arm+"_ns"] = vals[3]
            rows.append(row)
        for job in jobs.values():
            job.stdin.close()
            check(job.wait(timeout=5)==0 and not job.stdout.read(), "abnormal runner exit")
        return rows
    finally:
        for job in jobs.values():
            if job.poll() is None:
                job.kill()
                job.wait()
            job.stdin.close()
            job.stdout.close()


def percentile(values, p):
    i = (len(values)-1)*p
    j = int(i)
    return values[j] + (i-j)*(values[j+1]-values[j])


def analyze(rows):
    samples = {key:[] for key in CASES}
    for row,expected in zip(rows,schedule(),strict=True):
        check(set(row)==set(expected)|{"counters_ns","loop_ns"} and
              all(row[k]==v for k,v in expected.items()), "invalid schedule")
        check(all(type(row[k+"_ns"]) is int and row[k+"_ns"] > 0 for k in ARMS), "bad duration")
        if row["pair"] >= 0:
            samples[row["case"]].append(row)
    result = {}
    for key, group in samples.items():
        # Resample complete paired observations. Keep the two arms together.
        rng = random.Random(f"bootstrap/{SEED}/{key}")
        ratios = [r["loop_ns"]/r["counters_ns"] for r in group]
        dist = sorted(median(rng.choices(ratios,k=PAIRS)) for _ in range(BOOT))
        result[key] = dict(median_ns_per_call={
            arm:median(r[arm+"_ns"]/r["calls"] for r in group) for arm in ARMS},
            median_loop_over_counters=median(ratios),
            paired_95pct=[percentile(dist,p) for p in (0.025,0.975)],
            by_first={arm:median(v for v,r in zip(ratios,group) if r["first"]==arm) for arm in ARMS},
            by_half=[median(ratios[:PAIRS//2]),median(ratios[PAIRS//2:])],
            shortest_block_ns=min(r[arm+"_ns"] for r in group for arm in ARMS))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="rebuild runners and recompute recorded statistics")
    opt = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        tmp = Path(path)
        binaries = {arm:build(tmp,arm) for arm in ARMS}
        for key in ("contract_sha256","verifier_sha256"):
            check(binaries["loop"][key]==binaries["counters"][key], "incomparable proof inputs")
        check(len({b["objects"]["allocator.o"] for b in binaries.values()})==1, "allocator mismatch")
        if opt.check:
            record = json.loads(opt.check.read_bytes())
            check(record["config"]==config() and record["builds"]==binaries, "stale harness or binaries")
            check(record["results"]==analyze(record["raw"]), "statistics differ")
            print("Timing schedule, binaries and statistics reproduced.")
            return
        affinity = os.sched_getaffinity(0)
        cpu = max(affinity)
        try:
            os.sched_setaffinity(0,{cpu})
            rows = collect(tmp,cpu)
        finally:
            os.sched_setaffinity(0,affinity)
        model = next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name"))
        machine = dict(cpu=cpu, affinity=sorted(affinity), model=model, exclusive=False,
                       kernel=platform.release(), libc=platform.libc_ver(), python=platform.python_version(),
                       gcc=command("gcc","--version").splitlines()[0])
        record = dict(config=config(), builds=binaries, host=machine, raw=rows, results=analyze(rows),
                      metric="Median paired loop_ns / counters_ns. Above one favors cl_copy.",
                      timing="CLOCK_MONOTONIC_RAW sum of batches per arm. Includes bump, return accumulation and caller loop. Growth includes allocation, copy, write and release. Preparation, validation and destroy excluded.")
        print(json.dumps(record,sort_keys=True,indent=2,allow_nan=False))


if __name__ == "__main__":
    main()
