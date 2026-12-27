"""A paired, fixed-work comparison of one lock and independent shard locks."""
import argparse
from contextlib import ExitStack
from hashlib import sha256
from itertools import permutations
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

FLAGS = ["--target=x86_64-unknown-linux-gnu","-std=c17","-O3","-fno-lto","-pthread",
         "-Wall","-Wextra","-Werror","-I."]
CONTROL = ["-DCM_GLOBAL_LOCK"] + [f"-Dcm_{s}=glob_{s}" for s in ("create","get","put","destroy")]
LINK = ["gcc","-pthread","-fno-lto","timing.o","cmap.o","global.o","unit.o","allocator.o","-o","runner"]
WIDTHS = [1,2,4,8]
KEYS,CALLS,SEED,WARMUPS,ROUNDS = 49152,163840,1097123,2,18
NAMES = ["one","global16","sharded16"]
TASKS = ["uniform","hot","growth"]
COLUMNS = ("round workload workers impl elapsed_ns start_skew_ns first_finish_ns calls "
           "puts first_key_calls updated_reads final_checksum").split()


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
    for source in ("cmap.h","table.h","runtime/cmap.c"):
        (tmp/source).write_bytes((ROOT/source).read_bytes())
    (tmp/"timing.c").write_bytes((HERE/"timing.c").read_bytes())
    for name,source,extra in (("timing","timing.c",[]),("cmap","runtime/cmap.c",[]),
                              ("global","runtime/cmap.c",CONTROL)):
        run([frontend.CLANG,*FLAGS,*extra,"-c",source,"-o",name+".o"])
    base=ROOT/"evidence/table"
    record=json.loads((base/"receipt.json").read_bytes())
    for obj in ("unit.o","allocator.o"):
        require(digest(base/obj)==record["artifacts"][obj],"unexpected table artifact")
        (tmp/obj).write_bytes((base/obj).read_bytes())
    published=ROOT/"evidence/map/cmap.o"
    linked=published.exists()
    if linked:
        require(digest(tmp/"cmap.o")==digest(published),"different map binary")
        (tmp/"cmap.o").write_bytes(published.read_bytes())
    meta=dict(flags=FLAGS,control=CONTROL,link=LINK,script=digest(Path(__file__)),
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
        for i in range(calls):
            idx=i if grow else mix(i+1+2*KEYS)%KEYS
            if name=="hot" and mix(i+1+2*KEYS+CALLS)%10:
                idx=0
            first+=idx==0
            per_shard[keys[idx]%16]+=1
            if grow or i%5==0:
                puts+=1
                changed.add(idx)
        checksum=0
        for i,key in enumerate(keys):
            val=mix(KEYS+i+1)^(mask if i in changed else 0)
            checksum=mix(checksum^key^val)
        workloads[name]=dict(calls=calls,puts=puts,distinct_puts=len(changed),first_key=first,
                             per_shard=per_shard,final_checksum=checksum)
    return dict(one=storage(1),sixteen=storage(16),workloads=workloads)


def schedule(widths,smoke):
    rng=random.Random(SEED)
    cases=[(name,n) for name in TASKS for n in widths]
    orders={}
    for case in cases:
        orders[case]=[]
        for _ in range(ROUNDS//6):
            batches=list(permutations(NAMES))
            rng.shuffle(batches)
            orders[case].extend(batches)
    for block in ([-1] if smoke else range(-WARMUPS,ROUNDS)):
        for name,n in rng.sample(cases,len(cases)):
            for impl in orders[name,n][block]:
                yield [block,name,n,impl]


def collect(tmp,widths,smoke):
    raw=[]
    with ExitStack() as stack:
        runners={}
        try:
            for w in widths:
                runners[w]=stack.enter_context(sp.Popen(["./runner",str(w)],cwd=tmp,
                                                        stdin=sp.PIPE,stdout=sp.PIPE))
            for block,name,w,impl in schedule(widths,smoke):
                p=runners[w]
                p.stdin.write(f"{TASKS.index(name)} {NAMES.index(impl)}\n".encode())
                p.stdin.flush()
                require(select.select([p.stdout],[],[],20)[0],"runner timeout")
                fields=list(map(int,p.stdout.readline(300).split()))
                require(len(fields)==8,"incomplete run")
                raw.append([block,name,w,impl,*fields])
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


def analyze(raw,widths,oracle,smoke):
    samples={(name,w,impl):[] for name in TASKS for w in widths for impl in NAMES}
    for row,expected in zip(raw,schedule(widths,smoke),strict=True):
        require(len(row)==len(COLUMNS) and row[:4]==expected and
                all(type(x) is int for x in row[4:]),"invalid timing row")
        block,name,w,impl=expected
        dt,skew,early,calls,puts,first,changed,digest_out=row[4:]
        require(0<=skew<dt and 0<early<=dt and (w!=1 or (skew==0 and dt==early)),"bad clock")
        ref=oracle["workloads"][name]
        require([calls,puts,first,digest_out]==[ref[k] for k in
                ("calls","puts","first_key","final_checksum")] and 0<=changed<=calls-puts,"bad outputs")
        if block>=0:
            samples[name,w,impl].append(row[4:])
    if smoke:
        return
    results={}
    for (name,w,impl),rows in samples.items():
        def paired(other):
            return describe([a[0]/b[0] for a,b in zip(other,rows,strict=True)])
        results.setdefault(name,{}).setdefault(str(w),{})[impl]=dict(
            Mops_s=describe([r[3]*1000/r[0] for r in rows]),
            ns_call=describe([r[0]/r[3] for r in rows]),
            vs_one=paired(samples[name,w,"one"]),
            vs_global16=paired(samples[name,w,"global16"]),
            vs_one_thread=paired(samples[name,1,impl]),
            skew_fraction=describe([r[1]/r[0] for r in rows]),
            incomplete_overlap=sum(r[1]>=r[2] for r in rows))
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
        config=dict(build=meta,seed=SEED,warmups=WARMUPS,rounds=ROUNDS,
                    keys=KEYS,implementations=NAMES,row_fields=COLUMNS,traces=oracle)
        raw=collect(tmp,widths,args.check)
        results=analyze(raw,widths,oracle,args.check)
        if args.check:
            saved=json.loads((HERE/"results.json").read_bytes())
            require(config==saved["config"],"benchmark inputs differ")
            previous=[w for w in WIDTHS if w<=len(saved["host"]["allowed"])]
            require(saved["workers"]==previous and
                    analyze(saved["raw"],previous,oracle,False)==saved["results"],"replay mismatch")
            print(json.dumps(dict(status="pass",runs=len(raw),replayed=True,receipt=linked,
                  identical_runner=runner==saved["runner_sha256"],
                  recorded_cases=len(previous)*len(NAMES)*len(TASKS)),sort_keys=True))
        else:
            print(json.dumps(dict(config=config,raw=raw,results=results,host=host,workers=widths,
                                  runner_sha256=runner),sort_keys=True,allow_nan=False))


if __name__=="__main__":
    main()
