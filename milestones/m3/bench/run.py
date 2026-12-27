#!/usr/bin/env python3
"""Paired local screening of two existing vec.o files. No kernel recompilation."""
import argparse
import csv
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import platform
import random
import statistics as stats
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/"src"
ARMS=("loop","bulk")
GROUP={"build_32":1,"build_4096":1,"build_65536":1,"grow_4096":16,"grow_65536":4}
CASES=list(GROUP)
PAIRS=16
TARGET_NS=5_000_000
SEED=0xC13019
FLAGS=["-std=c17","-O3","-fno-lto","-Wall","-Wextra","-Werror"]


def check(cond,text):
    if not cond:
        raise ValueError(text)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def json_bytes(data):
    return (json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()


def collect(d,out):
    cpu=next(iter(os.sched_getaffinity(0)))
    rng=random.Random(SEED)
    procs={a:sp.Popen(["./"+a],cwd=d,stdin=sp.PIPE,stdout=sp.PIPE,text=True,bufsize=1) for a in ARMS}

    def measure(arm,name,rounds,seed):
        p=procs[arm]
        print(CASES.index(name),rounds,seed,file=p.stdin,flush=True)
        reply=p.stdout.readline().split()
        check(len(reply)==2 and int(reply[1])==cpu and int(reply[0])>0,
              f"{arm} runner failed, migrated or returned invalid sample")
        return int(reply[0])

    try:
        # Fix one repetition count per workload for both candidates before timing.
        # Median of three probes reduces the impact of transient scheduler noise.
        repeats={}
        for name in CASES:
            rates=[]
            for a in ARMS:
                reps=1
                while reps<2**20 and measure(a,name,reps,SEED)<600_000:
                    reps*=2
                t=stats.median(measure(a,name,reps,SEED) for _ in range(3))
                rates.append(t/reps)
            repeats[name]=max(1,round(TARGET_NS/min(rates)))
        with (out/"blocks.csv").open("w",newline="") as f:
            writer=csv.writer(f)
            writer.writerow(["pair","case","seed","first","rounds","operations","loop_ns","bulk_ns"])
            for pair in range(-2,PAIRS):
                order=CASES.copy()
                rng.shuffle(order)
                for name in order:
                    arms=ARMS if (pair+CASES.index(name))%2==0 else ARMS[::-1]
                    seed=rng.randrange(1,2**32)
                    reps=repeats[name]
                    values={a:measure(a,name,reps,seed) for a in arms}
                    writer.writerow([pair,name,seed,arms[0],reps,reps*GROUP[name],
                                     values["loop"],values["bulk"]])
    finally:
        for p in procs.values():
            p.stdin.close()
        for p in procs.values():
            check(p.wait(timeout=5)==0,"runner exited abnormally")


def timing(args):
    affinity=sorted(os.sched_getaffinity(0))
    cpu=affinity[-1]
    os.sched_setaffinity(0,{cpu})
    out=args.out
    out.mkdir(parents=True,exist_ok=False)
    model=next((s.split(":",1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                if s.startswith("model name")),"unknown")
    m=dict(cpu=cpu,cpu_model=model,kernel=platform.release(),libc=platform.libc_ver(),
           python=platform.python_version(),gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0],
           flags=FLAGS,script_sha256=digest(Path(__file__)),pairs=PAIRS,warmups=2,
           target_ns=TARGET_NS,seed=SEED,group=GROUP,object_sha256={},binary_sha256={},
           source_sha256={},common_object_sha256={},exploratory=True)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        for path in [SRC/"vec.h",SRC/"allocator.c",HERE/"timing.c"]:
            copy=d/path.name
            copy.write_bytes(path.read_bytes())
            m["source_sha256"][path.name]=digest(copy)
        for common in ["allocator","timing"]:
            sp.run(["gcc",*FLAGS,"-c",common+".c","-o",common+".o"],cwd=d,check=True)
            m["common_object_sha256"][common]=digest(d/(common+".o"))
        for a in ARMS:
            obj=d/(a+".o")
            obj.write_bytes(getattr(args,a).read_bytes())
            m["object_sha256"][a]=digest(obj)
            sp.run(["gcc","-fno-lto","timing.o","allocator.o",a+".o","-o",a],cwd=d,check=True)
            m["binary_sha256"][a]=digest(d/a)
        collect(d,out)
    m["blocks_sha256"]=digest(out/"blocks.csv")
    (out/"manifest.json").write_bytes(json_bytes(m))


def analyze(out):
    m=json.loads((out/"manifest.json").read_bytes())
    check(m["blocks_sha256"]==digest(out/"blocks.csv"),"raw trial digest mismatch")
    check(m["script_sha256"]==digest(Path(__file__)),"analysis script digest mismatch")
    check(m["group"]==GROUP and m["pairs"]==PAIRS,"case settings differ")
    for path in [SRC/"vec.h",SRC/"allocator.c",HERE/"timing.c"]:
        check(m["source_sha256"][path.name]==digest(path),"benchmark sources changed")
    rows=list(csv.DictReader(io.StringIO((out/"blocks.csv").read_text())))
    check(len(rows)==(2+PAIRS)*len(CASES),"unexpected row count")
    rng=random.Random(SEED+1)
    report={}
    for name in CASES:
        allrows=[s for s in rows if s["case"]==name]
        check([int(r["pair"]) for r in allrows]==list(range(-2,PAIRS)),"incomplete pairs")
        check(len({r["rounds"] for r in allrows})==1,"changed batch size")
        values=[]
        for r in allrows:
            i=int(r["pair"])
            check(r["first"]==ARMS[(i+CASES.index(name))%2],"unexpected order")
            n=int(r["operations"])
            check(n==GROUP[name]*int(r["rounds"]) and n>0,"unexpected sample size")
            check(int(r["loop_ns"])>0 and int(r["bulk_ns"])>0,"nonpositive duration")
            if i>=0:
                values.append((int(r["loop_ns"])/n,int(r["bulk_ns"])/n))
        ratios=[x/y for x,y in values]
        boot=sorted(stats.median(rng.choices(ratios,k=PAIRS)) for _ in range(5000))
        report[name]=dict(loop_median_ns=stats.median(x for x,y in values),
                          bulk_median_ns=stats.median(y for x,y in values),
                          median_paired_speedup=stats.median(ratios),
                          bootstrap95=[boot[124],boot[4874]],operations_per_batch=n,
                          pairs=PAIRS)
    return report


def summary(report):
    lines=["Exploratory only. Times are median nanoseconds per lifecycle or reserve call.",
           "Speedup is the median paired loop/bulk ratio. Above 1 favors bulk.",
           "case                  loop          bulk    speedup    95% bootstrap interval"]
    for name in CASES:
        r=report[name]
        lo,hi=r["bootstrap95"]
        lines.append(f"{name:<14} {r['loop_median_ns']:12.2f}  {r['bulk_median_ns']:12.2f}  "
                     f"{r['median_paired_speedup']:7.3f}x   [{lo:.3f}, {hi:.3f}]")
    lines.extend(["","Build includes init, n pushes, result probe and destruction.",
                  "Grow times reserve from n to 2n words, including allocation, copy and old release.",
                  "Both runners link the same allocator and harness. All counts are 32-bit words.",
                  "16 paired batches per case after two warmups. Input preparation is untimed.",
                  "Intervals reflect local variation on one shared worker. No release decision."])
    return "\n".join(lines)+"\n"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in (*ARMS,"out","replay"):
        p.add_argument("--"+k,type=Path)
    a=p.parse_args()
    if a.replay:
        check(not (a.loop or a.bulk or a.out),"--replay takes no other option")
        out=a.replay
    else:
        check(a.loop and a.bulk and a.out,"supply --loop OBJ --bulk OBJ --out DIR")
        timing(a)
        out=a.out
    report=analyze(out)
    for name,data in [("summary.json",json_bytes(report)),("summary.txt",summary(report).encode())]:
        if a.replay:
            check((out/name).read_bytes()==data,"stored analysis changed")
        else:
            (out/name).write_bytes(data)
    print(summary(report),end="")


if __name__=="__main__":
    main()
