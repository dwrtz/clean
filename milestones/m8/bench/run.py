"""Time M8 table operations or check correctness and replay recorded statistics."""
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
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EVIDENCE = ROOT/"evidence/table"
PROJECT = ROOT/"projects/table"
PROFILES = {"spread": (64,64), "eight": (64,8), "single": (64,1), "large": (1024,64)}
OPS = ("hit", "miss", "update", "build")
CASES = {f"{name}_{op}": (i,n,b,min(1024,4096*b//n) if op=="build" else 1)
         for name,(n,b) in PROFILES.items() for i,op in enumerate(OPS)}
BLOCKS, WARMUPS, TARGET, SEED = 24, 3, 12_000_000, 831271
LINK = ["gcc", "-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror",
        "timing.c", "unit.o", "allocator.o", "-o", "timing"]


def check(valid, message):
    if not valid:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(tmp):
    receipt = json.loads((EVIDENCE/"receipt.json").read_bytes())
    for name, expected in receipt["inputs"].items():
        check(digest(PROJECT/name) == expected, f"stale {name}")
    check(digest(PROJECT/"contract.lock") == receipt["contract"], "contract changed")
    check(digest(ROOT/"authority.json") == receipt["verifier"], "verifier changed")
    authority = json.loads((ROOT/"authority.json").read_bytes())
    for name, expected in authority["files"].items():
        check(digest(ROOT/name) == expected, f"changed verifier input {name}")
    objects = {}
    for name in ("unit.o", "allocator.o"):
        (tmp/name).write_bytes((EVIDENCE/name).read_bytes())
        objects[name] = digest(tmp/name)
        check(objects[name] == receipt["artifacts"][name], f"wrong {name}")
    (tmp/"timing.c").write_bytes((HERE/"timing.c").read_bytes())
    sp.run(LINK, cwd=tmp, check=True, timeout=30)
    return dict(receipt=digest(EVIDENCE/"receipt.json"), objects=objects,
                allocator_source=authority["files"]["runtime/allocator.c"],
                harness=digest(tmp/"timing.c"), driver=digest(Path(__file__)), link=LINK)


def calls(name, reps):
    op,n,_,batch = CASES[name]
    return reps * (n*batch if op==3 else 1024)


def schedule(sample, quick=False):
    """Reconstruct calibration, warmups and trials identically on replay."""
    rng = random.Random(SEED)
    reps = {}
    for name in CASES:
        if quick:
            sample("check", 0, name, 1, rng.randrange(1,2**32))
            continue
        count = 1
        def probe():
            return sample("pilot", 0, name, count, rng.randrange(1,2**32))
        while probe() < 1_000_000:
            count *= 2
            check(count <= 2**17, "implausible pilot throughput")
        duration = median([probe(), probe(), probe()])
        reps[name] = (count*TARGET + duration-1)//duration
        check(1 <= reps[name] <= 2**20, "invalid batch length")
    if not quick:
        for block in range(-WARMUPS, BLOCKS):
            order = list(CASES)
            rng.shuffle(order)
            seed = rng.randrange(1,2**32)
            for name in order:
                sample("warmup" if block < 0 else "trial", block, name, reps[name], seed)


def collect(tmp, quick):
    rows = []
    allowed = os.sched_getaffinity(0)
    cpu = max(allowed)
    try:
        try:
            os.sched_setaffinity(0, {cpu})
        except OSError:
            cpu = None
        with sp.Popen([str(tmp/"timing")], cwd=tmp, stdin=sp.PIPE, stdout=sp.PIPE) as worker:
            def sample(phase, block, case, reps, seed):
                args = (*CASES[case], reps, seed)
                worker.stdin.write((" ".join(map(str,args))+"\n").encode())
                worker.stdin.flush()
                check(select.select([worker.stdout], [], [], 10)[0], "runner timeout")
                line = worker.stdout.readline(160)
                check(line.endswith(b"\n"), "incomplete runner result")
                nonce, jobs, dt, start, end = map(int,line.split())
                check(nonce == seed and jobs == calls(case,reps) and dt > 0, "divergent request")
                check(cpu is None or cpu == start == end, "CPU migration")
                rows.append([phase,block,case,reps,seed,jobs,dt,start,end])
                return dt
            try:
                schedule(sample, quick)
                worker.stdin.close()
                check(worker.wait(timeout=5) == 0 and not worker.stdout.read(), "runner failed")
            finally:
                if worker.poll() is None:
                    worker.kill()
    finally:
        if cpu is not None:
            os.sched_setaffinity(0, allowed)
    model = next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("model name"))
    host = dict(cpu=cpu, allowed=sorted(allowed), exclusive=False, model=model,
                system=platform.platform(), libc=platform.libc_ver(), python=platform.python_version(),
                gcc=sp.check_output(["gcc","--version"], text=True).splitlines()[0])
    return host, rows


def analyze(rows, cpu):
    samples = {k:[] for k in CASES}
    it = iter(rows)
    def replay(phase, block, case, reps, seed):
        row = next(it, [])
        jobs = calls(case,reps)
        check(len(row)==9 and row[:6]==[phase,block,case,reps,seed,jobs], "changed schedule")
        dt, start, end = row[6:]
        check(type(dt) is int and dt > 0 and (cpu is None or cpu == start == end), "invalid sample")
        if phase == "trial":
            samples[case].append(dt/jobs)
        return dt
    schedule(replay)
    check(next(it, None) is None, "extra samples")
    result = {}
    for name, values in samples.items():
        ordered = sorted(values)
        def quantile(p):
            i = p*(len(ordered)-1)
            j = int(i)
            return ordered[j] + (i-j)*(ordered[j+1]-ordered[j])
        result[name] = dict(median_ns=median(values), p10_ns=quantile(.1), p90_ns=quantile(.9),
                            first_half_ns=median(values[:BLOCKS//2]), last_half_ns=median(values[BLOCKS//2:]))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="run all correctness checks and recompute saved statistics if present")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        config = dict(build=build(tmp), seed=SEED, target_ns=TARGET, warmups=WARMUPS, blocks=BLOCKS,
                      cases={k:list(v) for k,v in CASES.items()},
                      row_fields="phase block case reps seed calls elapsed_ns start_cpu end_cpu".split())
        host, rows = collect(tmp,args.check)
        runner = digest(tmp/"timing")
        saved = HERE/"results.json"
        if args.check:
            report = dict(status="pass", cases=len(rows), replayed=False)
            if saved.exists():
                record = json.loads(saved.read_bytes())
                check(record["config"] == config, "recorded benchmark inputs differ")
                check(record["results"] == analyze(record["raw"],record["host"]["cpu"]),
                      "recorded statistics differ")
                report.update(replayed=True, identical_runner=record["runner_sha256"]==runner)
        else:
            report = dict(config=config, host=host, runner_sha256=runner,
                          results=analyze(rows,host["cpu"]), raw=rows)
        print(json.dumps(report,sort_keys=True,allow_nan=False))


if __name__ == "__main__":
    main()
