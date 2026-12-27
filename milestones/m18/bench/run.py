"""Matched M11 scalar and M12 batching experiments, with independent latency passes."""
import argparse
from array import array
from collections import Counter
from contextlib import ExitStack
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

sys.dont_write_bytecode=True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
from core import frontend

FLAGS = ["--target=x86_64-unknown-linux-gnu","-std=c17","-O3","-fno-lto","-pthread",
         "-Wall","-Wextra","-Werror","-I."]
RENAME = ["objcopy"]+[f"--redefine-sym=cm_{s}=m11_{s}" for s in ("create","get","put","destroy")]
LINK = ["gcc","-pthread","-fno-lto","timing.o","scalar.o","batch.o","unit.o","allocator.o","-o","runner"]
WIDTHS = [1,2,4,8]
KEYS,CALLS,SEED,WARMUPS = 49152,163840,1097123,2
ROUNDS={"throughput":20,"latency":10}
BATCHES={"M11":1,"B1":1,"B4":4,"B16":16,"B64":64}
NAMES=list(BATCHES)
TASKS = ["uniform","hot","growth"]
COLUMNS = ("pass round workload workers impl elapsed_ns start_skew_ns first_finish_ns "
           "requests puts first_key_calls updated_reads final_checksum histogram_ns_count").split()


def require(test,why):
    if not test:
        raise ValueError(why)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def build(tmp):
    env = {k:v for k,v in os.environ.items() if k not in {
        "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX","COMPILER_PATH","LIBRARY_PATH"}}
    def run(args):
        return sp.check_output(args,cwd=tmp,env=env,timeout=30)
    (tmp/"runtime").mkdir()
    for source in ("batch.h","cmap.h","table.h","runtime/cmap.c","runtime/batch.c"):
        (tmp/source).write_bytes((ROOT/source).read_bytes())
    (tmp/"timing.c").write_bytes((HERE/"timing.c").read_bytes())
    for name,source in (("timing","timing.c"),("batch","runtime/batch.c"),("cmap","runtime/cmap.c")):
        run([frontend.CLANG,*FLAGS,"-c",source,"-o",name+".o"])
    base=ROOT/"evidence/map"
    rec=json.loads((base/"receipt.json").read_bytes())
    require(digest(base/"cmap.o")==digest(tmp/"cmap.o"),"M11 object mismatch")
    for name in ("cmap.o","unit.o","allocator.o"):
        require(digest(base/name)==rec["artifacts"][name],"unexpected M11 artifact")
        (tmp/name).write_bytes((base/name).read_bytes())
    run(RENAME+["cmap.o","scalar.o"])
    for name in ("cmap","scalar"):
        run(["objcopy","-O","binary","--only-section=.text",name+".o",name+".text"])
    require((tmp/"cmap.text").stat().st_size and
            digest(tmp/"cmap.text")==digest(tmp/"scalar.text"),"renamed M11 code changed")
    folder=ROOT/"evidence/batch"
    linked=(folder/"batch.o").exists()
    if linked:
        require(digest(tmp/"batch.o")==digest(folder/"batch.o"),"M12 object mismatch")
        if (folder/"receipt.json").exists():
            require(json.loads((folder/"receipt.json").read_bytes())["artifacts"]["batch.o"]==
                    digest(tmp/"batch.o"),"M12 receipt mismatch")
        (tmp/"batch.o").write_bytes((folder/"batch.o").read_bytes())
    meta=dict(flags=FLAGS,rename=RENAME,link=LINK,script=digest(Path(__file__)),
              files={str(p.relative_to(tmp)):digest(p) for p in sorted(tmp.rglob("*")) if p.is_file()})
    run(LINK)
    return meta,linked,digest(tmp/"runner")


def host_info():
    cpu=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
             if line.startswith("model name"))
    return dict(allowed=sorted(os.sched_getaffinity(0)),model=cpu,exclusive=False,
                system=platform.platform(),libc=platform.libc_ver(),python=platform.python_version(),
                clang=sp.check_output([frontend.CLANG,"--version"],text=True).splitlines()[0],
                gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])


def model():
    """Reconstruct all traces and final maps independently of the C runner."""
    mask=(1<<64)-1
    def mix(x):
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&mask
        x=((x^(x>>27))*0x94d049bb133111eb)&mask
        return x^(x>>31)
    keys=[mix(i+1) for i in range(KEYS)]
    require(0 not in keys and len(set(keys))==KEYS,"key generator failed")
    def storage(s):
        counts=[0]*s
        for key in keys:
            counts[key%s]+=1
        capacities=[]
        migrated=growth=0
        for n in counts:
            cap=0
            while n>cap//2:
                migrated+=cap//2
                cap=15 if cap==0 else 2*cap+1
                growth+=1
            capacities.append(cap)
        return dict(counts=counts,capacities=capacities,slots=sum(capacities),
                    growths_including_first=growth,migrations=migrated)
    workloads={}
    for name in TASKS:
        grow=name=="growth"
        calls=KEYS if grow else CALLS
        changed=set()
        first=puts=0
        per_shard=[0]*16
        shards=[]
        for i in range(calls):
            idx=i if grow else mix(i+1+2*KEYS)%KEYS
            if name=="hot" and mix(i+1+2*KEYS+CALLS)%10:
                idx=0
            first+=idx==0
            per_shard[keys[idx]%16]+=1
            shards.append(keys[idx]%16)
            if grow or i%5==0:
                puts+=1
                changed.add(idx)
        checksum=0
        for i,key in enumerate(keys):
            val=mix(KEYS+i+1)^(mask if i in changed else 0)
            checksum=mix(checksum^key^val)
        locks={impl:sum(len(set(shards[j:j+b])) for j in range(0,calls,b))
               for impl,b in BATCHES.items()}
        workloads[name]=dict(calls=calls,puts=puts,distinct_puts=len(changed),first_key=first,
                             locks=locks,per_shard=per_shard,final_checksum=checksum)
    reference=json.loads((ROOT/"bench11/results.json").read_bytes())["config"]["traces"]
    same={k:{a:b for a,b in v.items() if a!="locks"} for k,v in workloads.items()}
    require(reference["workloads"]==same and reference["sixteen"]==storage(16),
            "different requests or layout from M11")
    return dict(sixteen=storage(16),workloads=workloads)


def schedule(widths,smoke):
    # In each ten-round cycle use all cyclic shifts of a random order and
    # their reversals. Each position occurs twice and each pair balances.
    rng=random.Random(SEED)
    cases=[(name,n) for name in TASKS for n in widths]
    for mode,count in ROUNDS.items():
        orders={}
        for case in cases:
            schedule_rows=[rng.sample(NAMES,len(NAMES)) for _ in range(WARMUPS)]
            for _ in range(count//10):
                p=rng.sample(NAMES,len(NAMES))
                cycle=[p[i:]+p[:i] for i in range(len(p))]
                cycle+=[row[::-1] for row in cycle]
                rng.shuffle(cycle)
                schedule_rows.extend(cycle)
            orders[case]=schedule_rows
        for block in ([-1] if smoke else range(-WARMUPS,count)):
            for name,n in rng.sample(cases,len(cases)):
                for impl in orders[name,n][block+WARMUPS]:
                    yield [mode,block,name,n,impl]


def collect(tmp,widths,smoke):
    raw=[]
    with ExitStack() as stack:
        runners={}
        try:
            for w in widths:
                runners[w]=stack.enter_context(sp.Popen(["./runner",str(w)],cwd=tmp,
                                                        stdin=sp.PIPE,stdout=sp.PIPE))
            for mode,block,name,w,impl in schedule(widths,smoke):
                p=runners[w]
                latency=mode=="latency"
                p.stdin.write(f"{TASKS.index(name)} {NAMES.index(impl)} {int(latency)}\n".encode())
                p.stdin.flush()
                require(select.select([p.stdout],[],[],30)[0],"runner timeout")
                fields=list(map(int,p.stdout.readline(300).split()))
                require(len(fields)==8,"incomplete run")
                histogram=[]
                if latency:
                    count=(KEYS if name=="growth" else CALLS)//BATCHES[impl]
                    ticks=array("Q")
                    ticks.frombytes(p.stdout.read(count*8))
                    require(len(ticks)==count,"missing latencies")
                    histogram=[[ns,k] for ns,k in sorted(Counter(ticks).items())]
                raw.append([mode,block,name,w,impl,*fields,histogram])
            for p in runners.values():
                p.stdin.close()
                require(p.wait(timeout=5)==0 and not p.stdout.read(),"runner failed")
        finally:
            for p in runners.values():
                if p.poll() is None:
                    p.kill()
    return raw


def describe(xs):
    q=stats.quantiles(xs,n=10,method="inclusive")
    return dict(p10=q[0],median=stats.median(xs),p90=q[8])


def percentiles(bins):
    total=sum(bins.values())
    result={"samples":total}
    before=0
    for ns in sorted(bins):
        before+=bins[ns]
        for p in (50,95,99):
            if before*100>=total*p:
                result.setdefault(f"p{p}",ns)
    return result


def analyze(raw,widths,oracle,smoke):
    samples={(mode,name,w,impl):[] for mode in ROUNDS for name in TASKS for w in widths for impl in NAMES}
    for row,expected in zip(raw,schedule(widths,smoke),strict=True):
        require(len(row)==len(COLUMNS) and row[:5]==expected and
                all(type(x) is int for x in row[5:-1]),"invalid timing row")
        mode,block,name,w,impl=expected
        dt,skew,early,calls,puts,first,changed,digest_out,hist=row[5:]
        require(0<=skew<dt and 0<early<=dt and (w!=1 or (skew==0 and dt==early)),"bad clock")
        ref=oracle["workloads"][name]
        require([calls,puts,first,digest_out]==[ref[k] for k in
                ("calls","puts","first_key","final_checksum")] and 0<=changed<=calls-puts,"bad outputs")
        require(calls%(w*BATCHES[impl])==0,"incomplete batch")
        if mode=="latency":
            require(all(type(ns) is type(c) is int and 0<ns<=dt and c>0 for ns,c in hist)
                    and all(a[0]<b[0] for a,b in zip(hist,hist[1:]))
                    and sum(ns*c for ns,c in hist)<=dt*w
                    and sum(c for _,c in hist)==calls//BATCHES[impl],"invalid latency distribution")
        else:
            require(hist==[],"latency samples in throughput pass")
        if block>=0:
            samples[mode,name,w,impl].append(row[5:])
    if smoke:
        return
    results={}
    for (mode,name,w,impl),rows in samples.items():
        require(len(rows)==ROUNDS[mode],"wrong trial count")
        slot=results.setdefault(name,{}).setdefault(str(w),{}).setdefault(impl,{})
        slot[mode+"_skew_fraction"]=describe([r[1]/r[0] for r in rows])
        slot[mode+"_incomplete_overlap"]=sum(r[1]>=r[2] for r in rows)
        if mode=="latency":
            merged=Counter()
            tails=[]
            for r in rows:
                bins=dict(r[-1])
                merged.update(bins)
                tails.append(percentiles(bins)["p99"])
            slot["call_ns"]=percentiles(merged)
            slot["p99_by_round"]=describe(tails)
            continue
        def paired(workers,method):
            other=samples[mode,name,workers,method]
            return describe([a[0]/b[0] for a,b in zip(other,rows,strict=True)])
        slot.update(Mops_s=describe([r[3]*1000/r[0] for r in rows]),
            vs_M11=paired(w,"M11"),vs_single_M11=paired(1,"M11"),
            vs_B1=paired(w,"B1"),vs_single_same=paired(1,impl))
    return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    host=host_info()
    widths=[w for w in WIDTHS if w<=len(host["allowed"])]
    oracle=model()
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        meta,linked,runner=build(tmp)
        config=dict(build=meta,seed=SEED,warmups=WARMUPS,rounds=ROUNDS,batches=BATCHES,
                    keys=KEYS,implementations=NAMES,row_fields=COLUMNS,traces=oracle)
        raw=collect(tmp,widths,args.check)
        results=analyze(raw,widths,oracle,args.check)
        if args.check:
            saved=json.loads((HERE/"results.json").read_bytes())
            require(config==saved["config"],"benchmark inputs differ")
            previous=[w for w in WIDTHS if w<=len(saved["host"]["allowed"])]
            require(saved["workers"]==previous and
                    analyze(saved["raw"],previous,oracle,False)==saved["results"],"replay mismatch")
            print(json.dumps(dict(status="pass",runs=len(raw)//2,latency_runs=len(raw)//2,
                  replayed=True,receipt=linked,identical_runner=runner==saved["runner_sha256"],
                  recorded_cases=len(previous)*len(NAMES)*len(TASKS)),sort_keys=True))
        else:
            print(json.dumps(dict(config=config,raw=raw,results=results,host=host,workers=widths,
                                  runner_sha256=runner),sort_keys=True,allow_nan=False,separators=(',',':')))


if __name__=="__main__":
    main()
