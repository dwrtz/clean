"""Two pinned FIFO owners, shared map, synthetic open-loop arrivals."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import random
import select
from statistics import median
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from core import frontend
import mutex

METHODS={"scalar":(1,None),"fixed64":(64,None)}
METHODS.update({f"{b}/{age}":(b,age) for b in (16,64) for age in (0,1,5,20) if b==64 or age})
TRAFFIC=["uniform","burst64","hot"]
RATES=[500,1000,4000,8000,12000,16000,24000,32000,48000,64000] # kreq/s aggregate
WORKERS,SEED,KEYS,LIMIT=2,124235,49152,50000
ROUNDS=len(METHODS)
COLUMNS=("round traffic rate_khz method count puts first_key updated_reads checksum calls full age "
         "late unfinished window last first_start second_start p50 p95 p99 p999 maximum wait99 fill_hist").split()
LINK=["gcc","-pthread","-fno-lto","arrivals.o","dispatch.o","batch.o","unit.o","allocator.o","-o","runner"]

def require(x,msg):
    if not x:
        raise ValueError(msg)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def build(tmp):
    env={k:v for k,v in os.environ.items() if k not in {
        "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX","COMPILER_PATH","LIBRARY_PATH"}}
    def run(args):
        return sp.check_output(args,cwd=tmp,env=env,timeout=30)
    (tmp/"runtime").mkdir()
    for name in ("batch.h","cmap.h","dispatch.h","runtime/dispatch.c"):
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    (tmp/"arrivals.c").write_bytes((HERE/"arrivals.c").read_bytes())
    for name,source in (("dispatch","runtime/dispatch.c"),("arrivals","arrivals.c")):
        run([frontend.CLANG,*mutex.CC,"-c",source,"-o",name+".o"])
    base=ROOT/"evidence/batch"
    hashes=json.loads((base/"receipt.json").read_bytes())["artifacts"]
    for name in ("batch.o","unit.o","allocator.o"):
        require(digest(base/name)==hashes[name],"M12 artifact differs")
        (tmp/name).write_bytes((base/name).read_bytes())
    run(LINK)
    return dict(flags=mutex.CC,link=LINK,script=digest(Path(__file__)),
                files={str(p.relative_to(tmp)):digest(p) for p in sorted(tmp.rglob("*")) if p.is_file()})

def host():
    cpus=sorted(os.sched_getaffinity(0))
    require(len(cpus)>=WORKERS+1,"need two worker CPUs and a coordinator")
    model=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    return dict(cpus=cpus,workers=cpus[:2],coordinator=cpus[-1],exclusive=False,model=model,
                system=platform.platform(),libc=platform.libc_ver(),python=platform.python_version(),
                clang=sp.check_output([frontend.CLANG,"--version"],text=True).splitlines()[0],
                gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])

def size(rate):
    return min(131072,max(16384,rate//1000*8192))

def oracle():
    """Independent request and final state checks. All writes to a key agree."""
    mask=(1<<64)-1
    def mix(x):
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&mask
        x=((x^(x>>27))*0x94d049bb133111eb)&mask
        return x^(x>>31)
    keys=[mix(i+1) for i in range(KEYS)]
    require(0 not in keys and len(set(keys))==KEYS,"key generator")
    traces={}
    for name in ("uniform","hot"):
        changed=set()
        hot=puts=prior=0
        for count in sorted(set(map(size,RATES))):
            for i in range(prior,count):
                idx=mix(i+1+2*KEYS)%KEYS
                if name=="hot" and mix(i+1+2*KEYS+163840)%10:
                    idx=0
                hot+=idx==0
                if i%5==0:
                    puts+=1
                    changed.add(idx)
            checksum=0
            for i,key in enumerate(keys):
                v=mix(i+1+KEYS)^(mask if i in changed else 0)
                checksum=mix(checksum^key^v)
            traces[f"{name}/{count}"]=[puts,hot,checksum]
            prior=count
    return traces

def schedule(smoke):
    rng=random.Random(SEED)
    if smoke:
        for traffic in TRAFFIC:
            for method in METHODS:
                yield [-1,traffic,4000,method]
        return
    groups=[(t,r) for t in TRAFFIC for r in RATES]
    # A randomized cyclic rotation for each traffic and load. Every method
    # occurs at every position once. Keep a complete warm-up sweep as well.
    rows={}
    for case in groups:
        base=rng.sample(list(METHODS),ROUNDS)
        orders=[base[j:]+base[:j] for j in range(ROUNDS)]
        rng.shuffle(orders)
        rows[case]=[rng.sample(list(METHODS),ROUNDS),*orders]
    for trial in range(-1,ROUNDS):
        for traffic,rate in rng.sample(groups,len(groups)):
            for method in rows[traffic,rate][trial+1]:
                yield [trial,traffic,rate,method]

def collect(tmp,smoke):
    raw=[]
    with sp.Popen(["./runner"],cwd=tmp,stdin=sp.PIPE,stdout=sp.PIPE) as p:
        try:
            for row in schedule(smoke):
                _,traffic,rate,method=row
                cap,age=METHODS[method]
                mode={"scalar":0,"fixed64":1}.get(method,2)
                params=(TRAFFIC.index(traffic),rate,size(rate),mode,cap,1000*(age or 0))
                p.stdin.write(("%d %d %d %d %d %d\n"%params).encode())
                p.stdin.flush()
                require(select.select([p.stdout],[],[],30)[0],"runner timeout")
                f=list(map(int,p.stdout.readline(4096).split()))
                require(len(f)>=22 and len(f)%2==0,"missing trial")
                raw.append(row+f[:20]+[[list(x) for x in zip(f[20::2],f[21::2],strict=True)]])
            p.stdin.close()
            require(p.wait(timeout=10)==0 and not p.stdout.read(),"runner failed")
        finally:
            if p.poll() is None:
                p.kill()
    return raw

def analyze(raw,traces,smoke):
    grouped=defaultdict(list)
    for row,expected in zip(raw,schedule(smoke),strict=True):
        require(len(row)==len(COLUMNS) and row[:4]==expected,"schedule changed")
        require(all(type(x) is int and x>=0 for x in row[4:-1]),"invalid sample")
        trial,traffic,rate,method=expected
        cap,age=METHODS[method]
        (n,puts,hot,updated,checksum,calls,full,aged,late,unfinished,window,last,
         first,second,p50,p95,p99,p999,maximum,wait99,hist)=row[4:]
        require(n==size(rate) and window==n*1000000//rate and n%128==0,"invalid duration")
        require([puts,hot,checksum]==traces[f"{'hot' if traffic=='hot' else 'uniform'}/{n}"]
                and updated<=n-puts,"invalid map")
        require(0<=first<=second<last and last>(n-(64 if traffic=="burst64" else 1))*1000000//rate
                and (last>window)==(unfinished>0) and unfinished<=n,"invalid drain")
        require(0<p50<=p95<=p99<=p999<=maximum<=last and wait99<p99 and late<=n,"invalid tails")
        require(all((value<=LIMIT)==(late*1000<=n*(1000-p)) for p,value in
                    [(500,p50),(950,p95),(990,p99),(999,p999),(1000,maximum)]),"budget count")
        require(all(type(b) is type(k) is int and 1<=b<=cap and k>0 for b,k in hist)
                and all(x[0]<y[0] for x,y in zip(hist,hist[1:]))
                and sum(k for b,k in hist)==calls and sum(b*k for b,k in hist)==n,"bad fills")
        if method=="scalar":
            require(full==aged==0 and calls==n,"scalar grouped")
        else:
            require(full+aged==calls and full==dict(hist).get(cap,0),"trigger mismatch")
            if method=="fixed64" or traffic=="burst64":
                require(aged==0 and calls==n//cap,"unexpected partial batch")
            if traffic!="burst64":
                require(first>=min((cap-1)*WORKERS*1000000//rate,
                            1000*age if age is not None else window),"premature start")
        if trial>=0:
            grouped[traffic,rate,method].append(dict(zip(COLUMNS,row)))
    results=[]
    for (traffic,rate,method),rows in sorted(grouped.items()):
        require(len(rows)==ROUNDS,"missing rounds")
        cap,age=METHODS[method]
        n=size(rate)
        def med(f):
            return median(f(x) for x in rows)
        def rate_for(x,c):
            return c*1000/max(x["window"],x["last"])
        tails=[x["p99"] for x in rows]
        results.append(dict(traffic=traffic,workers=WORKERS,rate=rate/1000,method=method,cap=cap,
            age_us=age,count=n,rounds=ROUNDS,p50_us=med(lambda x:x["p50"])/1000,
            p95_us=med(lambda x:x["p95"])/1000,p99_us=median(tails)/1000,
            p999_us=med(lambda x:x["p999"])/1000,
            min_p99_us=min(tails)/1000,max_p99_us=max(tails)/1000,
            wait99_us=med(lambda x:x["wait99"])/1000,
            fill=med(lambda x:n/x["calls"]),full_pct=med(lambda x:100*x["full"]/x["calls"]),
            age_pct=med(lambda x:100*x["age"]/x["calls"]),
            unfinished_pct=med(lambda x:100*x["unfinished"]/n),
            worst_unfinished_pct=max(x["unfinished"] for x in rows)*100/n,
            late_pct=med(lambda x:100*x["late"]/n),
            pooled_late_pct=100*sum(x["late"] for x in rows)/(n*ROUNDS),
            goodput=med(lambda x:rate_for(x,n-x["late"])),
            drained_rate=med(lambda x:rate_for(x,n)),
            pass_rounds=sum(x["p99"]<=LIMIT and x["unfinished"]*100<=n for x in rows)))
    return results

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--pilot",action="store_true")
    args=parser.parse_args()
    host_info=host()
    traces=oracle()
    with TemporaryDirectory() as d:
        tmp=Path(d)
        meta=build(tmp)
        config=dict(build=meta,traces=traces,seed=SEED,workers=WORKERS,rounds=ROUNDS,
                    budget_ns=LIMIT,fields=COLUMNS,policies={k:list(v) for k,v in METHODS.items()})
        smoke=args.check or args.pilot
        raw=collect(tmp,smoke)
        if not smoke:
            print(json.dumps(dict(config=config,raw=raw,results=analyze(raw,traces,False),
                                  host=host_info),separators=(',',':'),sort_keys=True,allow_nan=False))
            return
        analyze(raw,traces,True)
        if args.pilot:
            print(json.dumps(raw))
            return
        saved=json.loads((HERE/"results.json").read_bytes())
        require(saved["config"]==config,"benchmark sources, binary, or schedule differ")
        results=analyze(saved["raw"],traces,False)
        require(saved["results"]==results,"summary changed")
        print(json.dumps(dict(status="pass",runs=len(raw),recorded_cases=len(results),
              rounds=ROUNDS,requests=sum(x["count"]*ROUNDS for x in results),
              replayed=True,identical_runner=True,dispatch_sha256=meta["files"]["dispatch.o"]),
              sort_keys=True))

if __name__=="__main__":
    main()
