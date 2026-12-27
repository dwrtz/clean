#!/usr/bin/env python3
"""Screen two already-checked x86-64 SAD objects. No kernel recompilation."""
import argparse
import csv
import hashlib
import io
import json
import math
import os
from pathlib import Path
import platform
import random
import secrets
import statistics as stats
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
WEIGHTS = {"tiny": 0.25, "short": 0.30, "block": 0.30, "large": 0.14, "stream": 0.01}
CRITICAL = ("tiny", "stream", "n31", "n32", "n33", "n4096")
CASES = (*WEIGHTS, "n31", "n32", "n33", "n4096", "n65536", "n262144", "n1048576")
N, WARMUPS, RESAMPLES = 30, 5, 10000
MIB = 2**20
ARMS = ("scalar", "avx2")
CFLAGS = ["-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(x):
    return (json.dumps(x, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def cache(name):
    result = sp.run(["getconf", name], stdout=sp.PIPE, stderr=sp.PIPE, text=True)
    v = result.stdout.strip()
    return int(v) if v.isdecimal() and int(v) > 0 else None


def optional(path):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return None


def environment(cpu, affinity):
    lines = Path("/proc/cpuinfo").read_text().strip().split("\n\n")
    cpus = [dict(map(str.strip, x.split(":", 1)) for x in row.splitlines() if ":" in x)
            for row in lines]
    part = next(c for c in cpus if c["processor"] == str(cpu))
    flags = part["flags"].split()
    check("avx2" in flags and "avx" in flags, "Requires OS-enabled AVX2")
    base = f"/sys/devices/system/cpu/cpu{cpu}"
    cpu_keys = ("vendor_id", "model name", "cpu family", "model", "stepping", "microcode", "flags")
    return dict(cpu=cpu, prior_affinity=affinity, pinned_affinity=sorted(os.sched_getaffinity(0)),
                properties={k:part.get(k) for k in cpu_keys},
                kernel=platform.release(), os=platform.system(), arch=platform.machine(),
                libc=platform.libc_ver(), python=platform.python_version(),
                cache_bytes={k: cache(k) for k in
                             ["LEVEL1_DCACHE_SIZE","LEVEL2_CACHE_SIZE","LEVEL3_CACHE_SIZE","LEVEL4_CACHE_SIZE"]},
                memory="First touch on pinned CPU. Physical placement unobserved.",
                governor=optional(base+"/cpufreq/scaling_governor"),
                smt_siblings=optional(base+"/topology/thread_siblings_list"),
                exclusive_cpu=False, sibling_occupancy=None,
                host="virtualized" if "hypervisor" in flags else "unknown")


def command(*cmd, cwd=None):
    return sp.check_output(cmd, cwd=cwd, text=True)


def timing(args):
    affinity = sorted(os.sched_getaffinity(0))
    cpu = args.cpu if args.cpu is not None else affinity[-1]
    check(cpu in affinity, "Selected CPU is outside this process's affinity")
    os.sched_setaffinity(0,{cpu})
    env = environment(cpu, affinity)
    llc = env["cache_bytes"]["LEVEL4_CACHE_SIZE"] or env["cache_bytes"]["LEVEL3_CACHE_SIZE"]
    # Each streaming job has two disjoint MiB spans. Keep the bank above twice LLC.
    jobs = max(64, (llc or 0)//MIB+1)
    check(jobs <= 1024, "LLC too large for this runner")
    seeds = {k:secrets.randbelow(2**32-1)+1 for k in ("data","order","bootstrap")}
    if args.seed is not None:
        rand = random.Random(args.seed)
        seeds = {k:rand.randint(1,2**32-1) for k in seeds}
    harness = (ROOT/"timing.c").read_bytes()
    objects = {k:getattr(args,k).read_bytes() for k in ARMS}
    manifest = dict(schema=1, environment=env, environment_sha256=sha(canonical(env)),
                    object_sha256={k:sha(v) for k,v in objects.items()},
                    controller_sha256=sha(Path(__file__).read_bytes()), harness_sha256=sha(harness),
                    compiler=command("gcc","--version").splitlines()[0],
                    linker=command("ld","--version").splitlines()[0],
                    compiler_target=command("gcc","-dumpmachine").strip(), seeds=seeds,
                    stream_bytes=jobs*2*MIB, llc_bytes=llc, warmup_blocks=WARMUPS, blocks=N,
                    weights=WEIGHTS, mandatory=list(CRITICAL), resamples=RESAMPLES,
                    note="Exploratory shared-worker run. No production release decision.")
    args.out.mkdir(parents=True,exist_ok=False)
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d/"timing.c").write_bytes(harness)
        code_sizes = {}
        for k,body in objects.items():
            obj = k+".o"
            (d/obj).write_bytes(body)
            check(not command("nm","-u",obj,cwd=d).strip(), f"{obj} contains undefined symbols")
            symbols = command("nm","-g","--defined-only",obj,cwd=d).splitlines()
            check(len(symbols)==1 and symbols[0].split()[1:]==["T","sad_"+k],
                  f"expected only sad_{k} in {obj}")
            code_sizes[k] = sum(int(t[1]) for t in map(str.split,command("size","-A",obj,cwd=d).splitlines())
                                if t and t[0].startswith(".text"))
        manifest["text_bytes"] = code_sizes
        build = ["gcc", *CFLAGS, "timing.c", "scalar.o", "avx2.o", "-o", "timing"]
        manifest["harness_build"] = build
        sp.run(build, cwd=d, check=True)
        manifest["executable_sha256"] = sha((d/"timing").read_bytes())
        asm = command("objdump","-d","--no-show-raw-insn","timing",cwd=d)
        (args.out/"disassembly.txt").write_text(asm)
        cmd = ["./timing",str(seeds["data"]),str(seeds["order"]),str(jobs)]
        manifest["run"] = cmd
        (args.out/"manifest.json").write_bytes(canonical(manifest))
        with (args.out/"blocks.csv").open("wb") as raw, (args.out/"events.txt").open("wb") as events:
            sp.run(cmd,cwd=d,stdout=raw,stderr=events,timeout=240,check=True)
    for name in ("blocks.csv","disassembly.txt","events.txt"):
        manifest[name+"_sha256"] = sha((args.out/name).read_bytes())
    (args.out/"manifest.json").write_bytes(canonical(manifest))


def validate(raw, stream_jobs):
    rows = list(csv.DictReader(io.StringIO(raw.decode("ascii"))))
    check(len(rows)==(N+WARMUPS)*len(CASES), "unexpected block count")
    expected = dict(tiny=320,short=960,block=60,large=60,stream=stream_jobs)
    frozen = {}
    pairs = {k:[] for k in CASES}
    first = {k:[] for k in CASES}
    short_batches = 0
    for i in range(-WARMUPS,N):
        off = (i+WARMUPS)*len(CASES)
        group = rows[off:off+len(CASES)]
        check({r["stratum"] for r in group}==set(CASES), "missing or repeated stratum")
        for pos, r in enumerate(group):
            k = r["stratum"]
            check(int(r["block"])==i and int(r["position"])==pos, "out-of-order block")
            n = int(r["bank_size"])
            check(n==expected.get(k,1) and r["first"] in ARMS, "invalid sample")
            v=[]
            for a in ARMS:
                reps, dt = int(r[a+"_rounds"]),int(r[a+"_total_ns"])
                check(dt>0 and reps>0 and frozen.setdefault((k,a),reps)==reps, "invalid timing or counts")
                short_batches += int(i>=0 and dt<10**7)
                v.append(dt/(n*reps))
            if i>=0:
                pairs[k].append(tuple(v))
                first[k].append(r["first"])
    check(all(v.count("avx2")==N//2 for v in first.values()), "unbalanced pair order")
    return pairs,first,short_batches


def limits(data):
    y = sorted(data)
    def q(p):
        x = (len(y)-1)*p
        a = int(x)
        return y[a]+(x-a)*(y[a+1]-y[a])
    return [q(0.025), q(0.975)]


def diagnose(values, first):
    def ratio(idx):
        return sum(values[i][0] for i in idx)/sum(values[i][1] for i in idx)
    ratios = [a/b for a,b in values]
    lag = (stats.correlation(ratios[:-1],ratios[1:])
           if len(set(ratios[1:]))>1 and len(set(ratios[:-1]))>1 else 0)
    drift = ratio(range(N//2,N))/ratio(range(N//2))-1
    d = {"last_vs_first_half_relative_speedup":drift, "lag1_speedup_correlation":lag}
    if first:
        d["ab_vs_ba_relative_speedup"] = (ratio([i for i,s in enumerate(first) if s=="scalar"]) /
                                          ratio([i for i,s in enumerate(first) if s=="avx2"])-1)
    return d


def analyze(directory):
    meta = json.loads((directory/"manifest.json").read_bytes())
    for file in ("blocks.csv","disassembly.txt","events.txt"):
        check(sha((directory/file).read_bytes())==meta[file+"_sha256"], "mismatch: "+file)
    check(sha(canonical(meta["environment"]))==meta["environment_sha256"],"environment mismatch")
    check(meta["controller_sha256"]==sha(Path(__file__).read_bytes())
          and meta["harness_sha256"]==sha((ROOT/"timing.c").read_bytes()), "changed benchmark code")
    check((meta["weights"],meta["mandatory"],meta["resamples"])==(WEIGHTS,list(CRITICAL),RESAMPLES),
          "changed policy")
    pairs,first,short = validate((directory/"blocks.csv").read_bytes(),meta["stream_bytes"]//(2*MIB))
    pairs["weighted"] = [tuple(sum(w*pairs[k][i][a] for k,w in WEIGHTS.items()) for a in range(2))
                         for i in range(N)]
    rand = random.Random(meta["seeds"]["bootstrap"])
    draws = {k:[] for k in pairs}
    worst = []
    for _ in range(RESAMPLES):
        sample = rand.choices(range(N),k=N)
        for k,p in pairs.items():
            draws[k].append(sum(p[i][0] for i in sample)/sum(p[i][1] for i in sample))
        worst.append(max(1/draws[k][-1] for k in CRITICAL))
    result = {}
    for k,p in pairs.items():
        s = stats.fmean(a for a,b in p)
        v = stats.fmean(b for a,b in p)
        result[k] = dict(scalar_ns=s,avx2_ns=v,speedup=s/v,speedup_ci95=limits(draws[k]),
                         slowdown_ci95=limits([1/r for r in draws[k]]),
                         diagnostic=diagnose(p,first.get(k)))
    for k,w in WEIGHTS.items():
        for a in ARMS:
            result[k][a+"_time_share"] = w*result[k][a+"_ns"]/result["weighted"][a+"_ns"]
    worst_limit = limits(worst)[1]
    above = result["weighted"]["speedup_ci95"][0]>1.02
    guard = worst_limit<=1.05
    code = max(meta["text_bytes"].values())<=4096
    return dict(results=result, measured_batches_under_10ms=short, measured_batches=N*len(CASES)*2,
                worst_critical_slowdown_upper95=worst_limit, aggregate_guard_pass=above,
                size_guard_pass=code, critical_guard_pass=guard, production_confirmation=False,
                note=meta["note"])


def summary(r):
    rows=[r["note"],"", "Mean nanoseconds per call | paired bootstrap interval for scalar / AVX2",
          "case            scalar          AVX2    speedup      95% interval"]
    for k in (*CASES,"weighted"):
        row = r["results"][k]
        lo, hi = row["speedup_ci95"]
        rows.append(f"{k:<10} {row['scalar_ns']:12.2f}  {row['avx2_ns']:12.2f}  "
                    f"{row['speedup']:8.3f}x   [{lo:.3f}, {hi:.3f}]")
    rows.extend(["",f"Worst critical slowdown, bootstrap upper limit {r['worst_critical_slowdown_upper95']:.3f}x",
                 f"Weighted lower limit >1.02x     {r['aggregate_guard_pass']}",
                 f"Worst slowdown limit <=1.05x   {r['critical_guard_pass']}",
                 f"Both text sections <=4096 B    {r['size_guard_pass']}",
                 f"Batches below 10 ms            {r['measured_batches_under_10ms']} / {r['measured_batches']}",
                 "See summary.json for order, drift, autocorrelation and workload shares."])
    return "\n".join(rows)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in (*ARMS,"out","replay"):
        p.add_argument("--"+k,type=Path)
    p.add_argument("--seed",type=int,help="Optional master seed for reproducing input banks and order")
    p.add_argument("--cpu",type=int)
    a=p.parse_args()
    if a.replay:
        check(not any(v is not None for k,v in vars(a).items() if k!="replay"),"--replay takes no other options")
        r = analyze(a.replay)
        check(canonical(r)==(a.replay/"summary.json").read_bytes() and
              summary(r)==(a.replay/"summary.txt").read_text(),"stored analysis differs")
    else:
        check(a.scalar and a.avx2 and a.out,"specify --scalar, --avx2 and --out, or --replay")
        timing(a)
        r = analyze(a.out)
        (a.out/"summary.json").write_bytes(canonical(r))
        (a.out/"summary.txt").write_text(summary(r))
    print(summary(r),end="")


if __name__=="__main__":
    main()
