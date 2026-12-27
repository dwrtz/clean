"""Paired native measurements and replay for the M8 and M9 table objects."""
import argparse
from contextlib import ExitStack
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
# Distinct key count, integer stride (zero selects random keys), tables per build batch.
PROFILES = {
    "seq64": (64,1,256), "eight64": (64,8,256), "skew64": (64,64,64), "random64": (64,0,256),
    "collide9": (64,255,256), "collide_both": (64,16320,64),
    "seq1024": (1024,1,32), "skew1024": (1024,64,4), "random1023": (1023,0,32),
    "random1024": (1024,0,32),
}
OPS = ("hit","miss","update","build")
CASES = {f"{name}_{op}": (i,j,n,batch if j==3 else 1)
         for i,(name,(n,stride,batch)) in enumerate(PROFILES.items()) for j,op in enumerate(OPS)}
BLOCKS, WARMUPS, TARGET, SEED, BOOT = 30, 3, 8_000_000, 943716, 10000
LINK = ["gcc","-std=c17","-O3","-fno-lto","-Wall","-Wextra","-Werror"]
WRAP = ["-DAUDIT","-Wl,--wrap=cl_alloc","-Wl,--wrap=cl_free"]
FIELDS = "capacity retained_bytes peak_bytes growths max_hit max_trace_miss max_any_miss sum_hit sum_trace_miss".split()


def check(test, msg):
    if not test:
        raise ValueError(msg)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def traces():
    text = [str(len(PROFILES))]
    for n,stride,_ in PROFILES.values():
        # Match the two random workloads on either side of the growth boundary.
        width = 1024 if n==1023 else n
        rng = random.Random(SEED + width)
        text.append(str(n))
        keys = ([1+stride*i for i in range(2*width)] if stride else
                [rng.getrandbits(64) for _ in range(2*width)])
        check(len(set(keys))==2*width and 0 not in keys, "non-unique key trace")
        text.extend(f"{k} {rng.getrandbits(64)} {m}" for k,m in zip(keys[:n],keys[width:]))
    return "\n".join(text)+"\n"


def build(tmp):
    authority = json.loads((ROOT/"authority.json").read_bytes())
    for name,value in authority["files"].items():
        check(digest(ROOT/name)==value, "modified verifier source "+name)
    flags = authority["clang"]
    cc = os.getenv("CLANG","clang-19")
    env = {k:v for k,v in os.environ.items() if k not in {
        "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX", "COMPILER_PATH", "LEAN_PATH", "LEAN_SRC_PATH"}}
    def run(args):
        return sp.check_output(args,cwd=tmp,env=env,timeout=30,text=True)
    (tmp/"allocator.c").write_bytes((ROOT/"runtime/allocator.c").read_bytes())
    (tmp/"timing.c").write_bytes((HERE/"timing.c").read_bytes())
    (tmp/"traces").write_text(traces())
    run([cc,flags[0],"-std=c17","-O3","-fno-lto","-Wall","-Wextra","-Werror",
         "-c","allocator.c","-o","allocator.o"])
    meta = dict(verifier=digest(ROOT/"authority.json"), flags=flags,
                allocator=digest(tmp/"allocator.o"), harness=digest(tmp/"timing.c"),
                traces=digest(tmp/"traces"), driver=digest(Path(__file__)), link=LINK, wrap=WRAP)
    audits, runners = {}, {}
    for v in (8,9):
        src = HERE/"baseline.c" if v==8 else PROJECT/"unit.c"
        supplied = HERE/"baseline.o" if v==8 else EVIDENCE/"unit.o"
        record = HERE/"baseline-receipt.json" if v==8 else EVIDENCE/"receipt.json"
        (tmp/"unit.c").write_bytes(src.read_bytes())
        run([cc,*flags,"-c","unit.c","-o","unit.o"])
        obj = digest(tmp/"unit.o")
        if v==8 or EVIDENCE.exists():
            receipt = json.loads(record.read_bytes())
            check(digest(src)==receipt["inputs"]["unit.c"] and
                  obj==digest(supplied)==receipt["artifacts"]["unit.o"] and
                  meta["allocator"]==receipt["artifacts"]["allocator.o"] and
                  meta["verifier"]==receipt["verifier"], f"stale M{v} inputs or outputs")
            if v==9:
                check(digest(EVIDENCE/"allocator.o")==meta["allocator"], "M9 allocator differs")
                check(digest(PROJECT/"contract.lock")==receipt["contract"] and
                      all(digest(PROJECT/k)==h for k,h in receipt["inputs"].items()), "stale M9 project")
            (tmp/"unit.o").write_bytes(supplied.read_bytes())
        meta[f"m{v}"] = dict(source=digest(src),object=obj)
        link = [*LINK,f"-DVERSION={v}","timing.c","unit.o","allocator.o"]
        run([*link,"-o",f"runner{v}"])
        runners[f"m{v}"] = digest(tmp/f"runner{v}")
        run([*link,*WRAP,"-o","audit"])
        rows = run(["./audit"]).splitlines()
        check(len(rows)==len(PROFILES), "wrong fixture count")
        audits[f"m{v}"] = {name:dict(zip(FIELDS,map(int,row.split()),strict=True))
                            for name,row in zip(PROFILES,rows)}
    return meta, audits, runners


def calls(case, reps):
    _,op,n,batch = CASES[case]
    return reps * (batch*n if op==3 else n*(1024//n))


def schedule(sample, quick=False):
    rng = random.Random(SEED)
    reps = {}
    for case in CASES:
        for version in (8,9):
            count=1
            def pilot():
                return sample("pilot",0,case,version,count,rng.randrange(1,2**32))
            if quick:
                sample("check",0,case,version,1,SEED)
                continue
            while pilot() < 500_000:
                count*=2
                check(count<=2**17,"implausible throughput")
            dt=median([pilot(),pilot(),pilot()])
            reps[case,version]=(count*TARGET+dt-1)//dt
            check(1<=reps[case,version]<=2**20,"invalid repetition count")
    if quick:
        return
    order={}
    for case in CASES:
        coins=[False,True]*(BLOCKS//2)
        rng.shuffle(coins)
        order[case]=coins
    for block in range(-WARMUPS,BLOCKS):
        cases=list(CASES)
        rng.shuffle(cases)
        seed=rng.randrange(1,2**32)
        for case in cases:
            for version in ((9,8) if order[case][block] else (8,9)):
                sample("warmup" if block<0 else "trial",block,case,version,reps[case,version],seed)


def collect(tmp,quick):
    allowed=os.sched_getaffinity(0)
    cpu=max(allowed)
    rows=[]
    try:
        try:
            os.sched_setaffinity(0,{cpu})
        except OSError:
            cpu=None
        with ExitStack() as resources:
            workers={v:resources.enter_context(sp.Popen([f"./runner{v}"],cwd=tmp,
                                                        stdin=sp.PIPE,stdout=sp.PIPE)) for v in (8,9)}
            def sample(phase,block,case,v,reps,seed):
                runner=workers[v]
                i,j,_,batch=CASES[case]
                runner.stdin.write(f"{i} {j} {reps} {batch} {seed}\n".encode())
                runner.stdin.flush()
                check(select.select([runner.stdout],[],[],15)[0], "runner timeout")
                nonce,jobs,dt,start,end=map(int,runner.stdout.readline(160).split())
                check(nonce==seed and jobs==calls(case,reps) and dt>0,"divergent request")
                check(cpu is None or cpu==start==end,"CPU migration")
                rows.append([phase,block,case,v,reps,seed,jobs,dt,start,end])
                return dt
            try:
                schedule(sample,quick)
                for proc in workers.values():
                    proc.stdin.close()
                    check(proc.wait(timeout=5)==0 and not proc.stdout.read(),"runner failed")
            finally:
                for proc in workers.values():
                    if proc.poll() is None:
                        proc.kill()
    finally:
        if cpu is not None:
            os.sched_setaffinity(0,allowed)
    model=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    host=dict(cpu=cpu,allowed=sorted(allowed),exclusive=False,model=model,
              system=platform.platform(),libc=platform.libc_ver(),python=platform.python_version(),
              clang=sp.check_output([os.getenv("CLANG","clang-19"),"--version"],text=True).splitlines()[0],
              gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])
    return host,rows


def analyze(rows,cpu):
    iterator=iter(rows)
    samples={k:{8:[],9:[]} for k in CASES}
    def replay(phase,block,case,v,reps,seed):
        row=next(iterator,[])
        jobs=calls(case,reps)
        check(len(row)==10 and row[:7]==[phase,block,case,v,reps,seed,jobs], "changed schedule")
        dt,start,end=row[7:]
        check(type(dt) is int and dt>0 and (cpu is None or cpu==start==end),"invalid sample")
        if phase=="trial":
            samples[case][v].append(dt/jobs)
        return dt
    schedule(replay)
    check(next(iterator,None) is None,"extra samples")
    out={}
    rng=random.Random(SEED+2)
    for case,s in samples.items():
        ratios=[a/b for a,b in zip(s[8],s[9],strict=True)]
        boot=sorted(median(rng.choices(ratios,k=BLOCKS)) for _ in range(BOOT))
        result=dict(median_ratio=median(ratios),ratio_ci95=[boot[BOOT//40],boot[-1-BOOT//40]])
        for v,a in s.items():
            result[f"m{v}"]=dict(median_ns=median(a),first_half_ns=median(a[:BLOCKS//2]),
                                 last_half_ns=median(a[BLOCKS//2:]))
        out[case]=result
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="check all fixtures and replay saved statistics")
    args=parser.parse_args()
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        build_info,layouts,runners=build(tmp)
        cfg=dict(build=build_info,seed=SEED,target_ns=TARGET,warmups=WARMUPS,blocks=BLOCKS,
                 bootstrap=BOOT,profiles={k:list(v) for k,v in PROFILES.items()},
                 cases={k:list(v) for k,v in CASES.items()},
                 row_fields="phase block case version reps seed calls elapsed_ns start_cpu end_cpu".split())
        host,rows=collect(tmp,args.check)
        if args.check:
            report=dict(status="pass",workloads=len(CASES),runs=len(rows),replayed=False,
                        m9_receipt=(EVIDENCE/"receipt.json").exists())
            saved=HERE/"results.json"
            if saved.exists():
                record=json.loads(saved.read_bytes())
                check(record["config"]==cfg,"recorded benchmark inputs differ")
                check(record["layouts"]==layouts,"allocation or probe counts changed")
                check(record["results"]==analyze(record["raw"],record["host"]["cpu"]),
                      "recorded statistics differ")
                report.update(replayed=True,identical_runners=record["runner_sha256"]==runners)
        else:
            report=dict(config=cfg,host=host,runner_sha256=runners,layouts=layouts,raw=rows,
                        results=analyze(rows,host["cpu"]))
        print(json.dumps(report,sort_keys=True,allow_nan=False))


if __name__=="__main__":
    main()
