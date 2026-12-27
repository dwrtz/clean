"""Matched end-to-end fork/join timings. Print a JSON record or replay one."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import random
import select
import statistics as stats
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
from core import frontend

PROJECT = ROOT/"projects/clip"
EVIDENCE = ROOT/"evidence/clip"
LAUNCH = ["--target=x86_64-unknown-linux-gnu","-std=c17","-O3","-fno-lto","-pthread","-Wall","-Wextra","-Werror"]
LINK = ["gcc","-pthread","-fno-lto","-Wl,--wrap=pthread_create",
        "timing.o","serial.o","manual.o","unit.o","launcher.o","-o","runner"]
SIZES = [4096,262144,4194304]
WIDTHS = [1,2,4,8,9]
SEED, WARMUPS, TARGET = 118703, 2, 3_000_000
NAMES = ["serial","manual","m10"]


def check(cond,msg):
    if not cond:
        raise ValueError(msg)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def build(tmp):
    cc = frontend.CLANG
    env = {k:v for k,v in os.environ.items() if k not in {
        "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX","COMPILER_PATH","LIBRARY_PATH"}}
    def run(args):
        return sp.check_output(args,cwd=tmp,env=env,timeout=30,text=True)
    for name in ("timing.c","serial.c","manual.c"):
        (tmp/name).write_bytes((HERE/name).read_bytes())
    (tmp/"unit.c").write_bytes((PROJECT/"unit.c").read_bytes())
    template = ROOT/"runtime/fork.c.in"
    (tmp/"launcher.c").write_text(template.read_text().replace("@ENTRY@","parallel_clip")
                                  .replace("@WORKER@","clip_chunk"))
    for name in ("unit","serial","launcher","manual","timing"):
        opts = frontend.FLAGS if name in ("unit","serial") else LAUNCH
        run([cc,*opts,"-c",name+".c","-o",name+".o"])
    meta = dict(flags=list(frontend.FLAGS),launch=LAUNCH,link=LINK,script=digest(Path(__file__)),
                template=digest(template),
                files={p.name:digest(p) for p in sorted(tmp.iterdir())})
    verified = (EVIDENCE/"receipt.json").is_file()
    if verified:
        rec = json.loads((EVIDENCE/"receipt.json").read_bytes())
        check(rec["inputs"]["unit.c"]==meta["files"]["unit.c"],"worker source changed")
        for name in ("launcher.c","unit.o","launcher.o"):
            a = EVIDENCE/name
            check(meta["files"][name]==rec["artifacts"][name]==digest(a),"stale "+name)
            (tmp/name).write_bytes(a.read_bytes())
    run(LINK)
    return meta,verified,digest(tmp/"runner")


def cases(widths):
    return [(0,1)] + [(op,w) for w in widths for op in (1,2)]


def schedule(widths, sample, quick=False):
    """Counterbalance both order and ordinal position within each size."""
    rng = random.Random(SEED)
    grid = cases(widths)
    reps = {}
    for n in SIZES:
        for op,w in grid:
            if quick:
                sample("check",0,n,op,w,1)
                continue
            count=1
            def pilot():
                return sample("pilot",0,n,op,w,count)
            while pilot() < 250000:
                count*=2
                check(count<=32768,"pilot too fast")
            dt=stats.median([pilot(),pilot(),pilot()])
            reps[n,op,w]=max(1,round(count*TARGET/dt))
    if quick:
        return
    orders={}
    for n in SIZES:
        base=rng.sample(grid,len(grid))
        cycle=[base[i:]+base[:i] for i in range(len(grid))]
        cycle.extend([list(reversed(row)) for row in cycle])
        rng.shuffle(cycle)
        orders[n]=cycle
    for block in range(-WARMUPS,2*len(grid)):
        for n in rng.sample(SIZES,len(SIZES)):
            for op,w in orders[n][block]:
                sample("warmup" if block<0 else "trial",block,n,op,w,reps[n,op,w])


def host_info():
    model = next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("model name"))
    return dict(allowed=sorted(os.sched_getaffinity(0)),model=model,exclusive=False,
                system=platform.platform(),libc=platform.libc_ver(),python=platform.python_version(),
                clang=sp.check_output([frontend.CLANG,"--version"],text=True).splitlines()[0],
                gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])


def collect(tmp,widths,quick):
    rows=[]
    with sp.Popen(["./runner"],cwd=tmp,stdin=sp.PIPE,stdout=sp.PIPE) as worker:
        def sample(phase,block,n,op,w,reps):
            worker.stdin.write(f"{op} {n} {w} {reps}\n".encode())
            worker.stdin.flush()
            check(select.select([worker.stdout],[],[],20)[0],"timeout")
            result=list(map(int,worker.stdout.readline(256).split()))
            check(len(result)==6,"incomplete sample")
            rows.append([phase,block,n,op,w,reps,*result])
            return result[0]
        try:
            schedule(widths,sample,quick)
            worker.stdin.close()
            check(worker.wait(timeout=3)==0 and not worker.stdout.read(),"runner failed")
        finally:
            if worker.poll() is None:
                worker.kill()
    return rows


def describe(samples):
    p=stats.quantiles(samples,n=10,method="inclusive")
    return dict(p10=p[0],median=stats.median(samples),p90=p[8])


def pair(seq,x):
    return describe([u/v for u,v in zip(seq,x,strict=True)])


def analyze(rows,allowed,widths,quick=False):
    iterator=iter(rows)
    samples={(n,o,w):[] for n in SIZES for o,w in cases(widths)}
    seen={}
    def replay(phase,block,n,op,w,reps):
        row=next(iterator,[])
        check(len(row)==12 and row[:6]==[phase,block,n,op,w,reps],"changed schedule")
        elapsed,spawned,count,checksum,cpu_a,cpu_b=row[6:]
        check(type(elapsed) is int and elapsed>0 and spawned==reps*(w-1),"creation or timing error")
        check(cpu_a in allowed[:w] and cpu_b in allowed[:w],"wrong affinity")
        check(0<count<n and seen.setdefault(n,(count,checksum))==(count,checksum),"output mismatch")
        if phase=="trial":
            samples[n,op,w].append(elapsed/reps)
        return elapsed
    schedule(widths,replay,quick)
    check(next(iterator,None) is None,"extra samples")
    if quick:
        return seen
    report={}
    for n in SIZES:
        result={}
        for op,w in cases(widths):
            x=samples[n,op,w]
            entry=dict(ns_call=describe(x),ns_word=stats.median(x)/n,
                       effective_GBs=16*n/stats.median(x),vs_serial=pair(samples[n,0,1],x))
            if op==2:
                entry.update(vs_manual=pair(samples[n,1,w],x),vs_one=pair(samples[n,2,1],x))
            result[f"{NAMES[op]}_{w}"]=entry
        report[str(n)] = result
    return report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    host=host_info()
    widths=[w for w in WIDTHS if w<=len(host["allowed"])]
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        build_info,verified,runner=build(tmp)
        config=dict(build=build_info,seed=SEED,warmups=WARMUPS,target_ns=TARGET,
                    sizes=SIZES,implementations=NAMES,
                    row_fields="phase block words impl workers reps elapsed_ns creates hits checksum cpu_start cpu_end".split())
        raw=collect(tmp,widths,args.check)
        summaries=analyze(raw,host["allowed"],widths,args.check)
        if args.check:
            status=dict(status="pass",runs=len(raw),replayed=False,receipt=verified)
            saved=HERE/"results.json"
            if saved.exists():
                rec=json.loads(saved.read_bytes())
                check(rec["config"]==config,"benchmark inputs differ")
                cpus=rec["host"]["allowed"]
                cols=[w for w in WIDTHS if w<=len(cpus)]
                check(rec["workers"]==cols and rec["rounds"]==2*len(cases(cols)),"wrong trial dimensions")
                check(rec["results"]==analyze(rec["raw"],cpus,cols),"different statistics")
                for row in rec["raw"]:
                    check(summaries[row[2]]==tuple(row[8:10]),"recorded output differs")
                status.update(replayed=True,identical_runner=runner==rec["runner_sha256"],
                              recorded_cases=len(SIZES)*len(cases(cols)))
            print(json.dumps(status,sort_keys=True))
        else:
            record=dict(config=config,host=host,workers=widths,rounds=2*len(cases(widths)),
                        runner_sha256=runner,raw=raw,results=summaries)
            print(json.dumps(record,sort_keys=True,allow_nan=False))


if __name__=="__main__":
    main()
