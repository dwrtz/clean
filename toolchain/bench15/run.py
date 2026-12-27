"""Paired M14 vs M15 with continuous readers, concurrent growth and live collection."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
import base64
import itertools
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import zlib

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from core import frontend
import mutex

READERS=[1,4,7]
MODES=["throughput","latency"]
TYPES=["warm","growth"]
BUILDS=["m14","scalar","guard","defer"]
PRE,END,WARM,WIDTH,FIXED,PERIOD=12288,196608,49152,16,262144,65536
STEPS=[6,8]
SEEDS=[190219,719317]
FIELDS=("writer_start writer_end base_bytes pre_bytes peak_bytes mid_bytes final_bytes "
        "pre_releases live_releases post_releases allocations checksum scans").split()
LINK=["gcc","-pthread","-fno-lto","race.o","epoch_map.o","old.o",
      *("-Wl,--wrap="+f for f in ["malloc","calloc","aligned_alloc","free"]),"-o","runner"]
PACK=struct.Struct("<HQ")

def require(value,message):
    if not value:
        raise ValueError(message)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def build(d):
    env={k:v for k,v in os.environ.items() if k not in {
        "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX","COMPILER_PATH","LIBRARY_PATH"}}
    def run(cmd):
        return sp.check_output(cmd,cwd=d,env=env,timeout=30)
    (d/"runtime").mkdir()
    for f in ["cmap.h","batch.h","atomic_map.h","epoch_map.h","runtime/epoch_map.c","runtime/atomic_map.c"]:
        (d/f).write_bytes((ROOT/f).read_bytes())
    (d/"race.c").write_bytes((HERE/"race.c").read_bytes())
    for f in ["race.c","runtime/atomic_map.c","runtime/epoch_map.c"]:
        run([frontend.CLANG,*mutex.CC,"-c",f,"-o",Path(f).stem+".o"])
    require(digest(d/"atomic_map.o")==digest(ROOT/"evidence/atomic/atomic_map.o"),"M14 object mismatch")
    names=[s.split()[-1] for s in run(["nm","--defined-only","-g","atomic_map.o"]).decode().splitlines()]
    require(set(names)=={"cm_create","cm_put","cm_get","cm_collect","cm_destroy","cm_batch"},"M14 symbols changed")
    rename=["objcopy"]+[f"--redefine-sym={s}=old_{s[3:]}" for s in names]+["atomic_map.o","old.o"]
    run(rename)
    for name in ("atomic_map","old"):
        run(["objcopy","-O","binary","--only-section=.text",name+".o",name+".text"])
    require((d/"old.text").stat().st_size>0 and digest(d/"atomic_map.text")==digest(d/"old.text"),
            "symbol renaming changed M14 instructions")
    run(LINK)
    return dict(flags=mutex.CC,rename=rename,link=LINK,script=digest(Path(__file__)),
                files={str(p.relative_to(d)):digest(p) for p in sorted(d.rglob("*")) if p.is_file()})

def host():
    cpus=sorted(os.sched_getaffinity(0))
    require(len(cpus)>=2,"need at least two CPUs")
    model=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    return dict(allowed=cpus,coordinator=cpus[-1],exclusive=False,model=model,system=platform.platform(),
                libc=platform.libc_ver(),python=platform.python_version(),
                clang=sp.check_output([frontend.CLANG,"--version"],text=True).splitlines()[0],
                gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])

def oracle():
    mask=(1<<64)-1
    def mix(x):
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&mask
        x=((x^(x>>27))*0x94d049bb133111eb)&mask
        return x^(x>>31)
    sizes=[0]*WIDTH
    caps=[0]*WIDTH
    counts=Counter()
    previous=0
    keys=set()
    results={}
    for i in range(1,END+1):
        k,v=mix(i),mix(i+END)
        require(k and v and k not in keys,"colliding key")
        keys.add(k)
        s=k%WIDTH
        sizes[s]+=1
        if sizes[s]>caps[s]//2:
            caps[s]=2*caps[s]+1 if caps[s] else 15
            counts[caps[s]]+=1
        previous=mix(previous^k^v)
        if i in (PRE,WARM,END):
            results[str(i)]=dict(population=sizes[:],capacity=caps[:],allocated=sum(counts.values())+1,
                                 checksum=previous,all_cells=sum(k*v for k,v in counts.items()))
    for t in [PRE,WARM]:
        r=results[str(t)]
        def trace(reader):
            h=miss=0
            for j in range(PERIOD):
                x=reader*PERIOD+j
                if mix(x+2*END)%20:
                    i=mix(x+5*END)%t+1
                    h=mix(h^mix(i)^mix(i+END))
                else:
                    k=mix(x+8*END)
                    require(k not in keys and k,"miss generator collision")
                    h=mix(h^k)
                    miss+=1
            return [h,miss]
        r["streams"]=[trace(j) for j in range(max(READERS))]
    return results

def schedule(seed,replay):
    rng=random.Random(seed)
    for mode in MODES:
        cases=list(itertools.product(TYPES,READERS))
        orders={}
        for kind,n in cases:
            names=BUILDS if kind=="growth" else BUILDS[:3]
            order=[rng.sample(names,len(names))]
            # Every provider occupies every position equally often in each half.
            for _ in range(2):
                row=rng.sample(names,len(names))
                square=[row[i:]+row[:i] for i in range(len(row))]
                rng.shuffle(square)
                order+=square
            orders[kind,n]=order
        for trial in range(-1,0 if replay else max(STEPS)):
            for kind,n in rng.sample(cases,len(cases)):
                if trial>=STEPS[TYPES.index(kind)]:
                    continue
                for name in orders[kind,n][trial+1]:
                    yield [mode,trial,kind,n,name]

def pack(fields):
    peak,*pairs=fields
    data=b"".join(PACK.pack(*p) for p in zip(pairs[::2],pairs[1::2],strict=True))
    return [peak,base64.b64encode(zlib.compress(data,1)).decode()]

def unpack(h,n):
    peak,b64=h
    raw=zlib.decompress(base64.b64decode(b64,validate=True))
    pairs=list(PACK.iter_unpack(raw))
    limit=peak if peak<4096 else 4096+peak.bit_length()-1
    require(sum(k for x,k in pairs)==n and all(0<x<=limit and k and (x<4096 or x>=4108) for x,k in pairs)
            and all(a[0]<b[0] for a,b in zip(pairs,pairs[1:])) and
            ((n==0 and peak==0) or (n and pairs[-1][0]==limit)),"histogram mismatch")
    return dict(pairs)

def collect(d,seed,replay):
    measurements=[]
    with sp.Popen(["./runner"],cwd=d,stdin=sp.PIPE,stdout=sp.PIPE) as p:
        try:
            def fields():
                line=p.stdout.readline(256*1024)
                require(line.endswith(b"\n"),"runner failed")
                return list(map(int,line.split()))
            for case in schedule(seed,replay):
                mode,_,kind,n,name=case
                p.stdin.write(f"{TYPES.index(kind)} {MODES.index(mode)} {n} {BUILDS.index(name)}\n".encode())
                p.stdin.flush()
                vals=fields()
                streams=[fields() for _ in range(n)]
                scans=[fields() for _ in range(vals[-1])]
                measurements.append([case,vals,streams,scans,pack(fields()),pack(fields())])
            p.stdin.close()
            require(p.wait(timeout=30)==0 and not p.stdout.read(),"runner failed")
        finally:
            if p.poll() is None:
                p.kill()
    return measurements

def quantile(h,p):
    total=sum(h.values())
    cum=0
    for x in sorted(h):
        cum+=h[x]
        if cum*1000>=p*total:
            return x if x<4096 else (1<<(x-4096+1))-1

def audit(row,expected,oracle):
    case,raw,streams,scans,hr,hw=row
    require(case==expected and len(raw)==len(FIELDS) and all(type(x) is int and x>=0 for x in raw),
            "measurement fields")
    mode,_,kind,n,name=case
    live=kind=="growth"
    old=name=="m14"
    timed=mode=="latency"
    before=oracle[str(PRE if live else WARM)]
    end=oracle[str(END if live else WARM)]
    a,b,base,pre,peak,mid,final,first,online,after,total,checksum,calls=raw
    header=16 if old else 24
    cap=lambda d: sum(d["capacity"])*16+WIDTH*header+base
    uncollected=pre+16*(end["all_cells"]-before["all_cells"])+header*(end["allocated"]-before["allocated"])
    require(base==128*WIDTH+(64 if old else 16512) and pre==cap(before) and final==cap(end) and
            total==end["allocated"] and first==before["allocated"]-1-WIDTH and
            online+after==total-before["allocated"] and checksum==end["checksum"],"allocation or key oracle")
    require(pre<=peak<=uncollected and final<=mid<=peak and
            (not online)==(mid==uncollected) and (not after)==(mid==final),"memory accounting")
    require(len(streams)==n and all(0<=s<e and count>0 and count%64==0 and (live or count==FIXED)
                                   for s,e,count,h,m in streams),"bad reader data")
    require([r[3:] for r in streams]==before['streams'][:n],"bad reader trace")
    lo=min(x[0] for x in streams)
    hi=max(x[1] for x in streams)
    start=max(x[0] for x in streams)
    finish=min(x[1] for x in streams)
    put_count=END-PRE if live else 0
    read_count=sum(x[2] for x in streams)
    if live:
        require(a<b and b<=finish,"invalid stop")
        lo=min(lo,a)
        start=max(start,a)
        finish=b
    else:
        require(a==b==0,"unexpected writer")
    require(len(scans)==calls and (not calls or (live and name in ("scalar","guard"))) and
            sum(x[3] for x in scans)==online,"scan count")
    observed=mark=before_stop=0
    for ticket,s,e,amount in scans:
        require(mark<ticket<put_count and ticket%1024==0 and a<=s<e and observed<=s and
                amount>=0,"scan order")
        if e<=b:
            before_stop+=amount
        mark,observed=ticket,e
    rh=unpack(hr,read_count if timed else 0)
    wh=unpack(hw,put_count if timed else 0)
    require(hr[0]<=hi-lo and hw[0]<=b-a,"bad durations")
    return dict(reads=read_count,puts=put_count,span_ns=hi-lo,
                read_mps=read_count*1000/(hi-lo),write_mps=put_count*1000/(b-a) if live else 0,
                no_overlap=start>=finish,peak=peak,mid=mid,pre=pre,final=final,
                released=online,before_stop=before_stop,post=after,calls=calls,
                scan_ns=sum(x[2]-x[1] for x in scans),read_hist=rh,put_hist=wh)

def analyze(rows,seed,oracle,replay):
    grouped=defaultdict(list)
    totals=Counter()
    for row,case in zip(rows,schedule(seed,replay),strict=True):
        result=audit(row,case,oracle)
        mode,trial,kind,n,name=case
        if trial<0 and not replay: continue
        grouped[mode,kind,n,name].append(result)
        totals[mode+"_reads"]+=result["reads"]
        totals[mode+"_writes"]+=result["puts"]
        totals["trials"]+=1
        if name in ("scalar","guard") and kind=="growth":
            totals["online_trials"]+=1
            totals["released_before_stop"]+=result["before_stop"]
            totals["released_during_pass"]+=result["released"]
            totals["released_after_join"]+=result["post"]
    summary=[]
    for kind,n,name in itertools.product(TYPES,READERS,BUILDS):
        if name=="defer" and kind=="warm": continue
        d=grouped["throughput",kind,n,name]
        lat=grouped["latency",kind,n,name]
        line=dict(kind=kind,readers=n,provider=name,rounds=len(d))
        for k in ["read_mps","write_mps","peak","mid","pre","final","released","before_stop",
                  "post","calls","scan_ns","span_ns"]:
            line[k]=median(r[k] for r in d)
        for mode,rr in (("throughput",d),("latency",lat)):
            line[mode+"_partial"]=sum(x["no_overlap"] for x in rr)
        for k in ("read","put"):
            h=Counter()
            for row in lat:
                h.update(row[k+"_hist"])
            for q in [500,990,999]:
                line[f"{k}_q{q}_ns"]=quantile(h,q)
        for x in (["m14","defer"] if kind=="growth" else ["m14"]):
            base=grouped["throughput",kind,n,x]
            for k in (["read","write"] if kind=="growth" else ["read"]):
                ratios=[a[k+"_mps"]/b[k+"_mps"] for a,b in zip(d,base,strict=True)]
                line[k+"_vs_"+x]=median(ratios)
        summary.append(line)
    return {"totals":dict(totals),"rows":summary}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    cli.add_argument("--pilot",action="store_true")
    cli.add_argument("--run",type=int,choices=(1,2),default=1)
    args=cli.parse_args()
    site=host()
    replay=args.pilot or args.check
    require(replay or len(site["allowed"])>=9,"full experiment requires 9 CPUs")
    trace=oracle()
    with TemporaryDirectory() as path:
        d=Path(path)
        meta=build(d)
        config=dict(build=meta,oracle=trace,readers=READERS,seeds=SEEDS,rounds=STEPS,
                    fields=FIELDS,base=PRE,final=END,warm=WARM,reads_per_worker=FIXED,
                    period=PERIOD,width=WIDTH,group=64,interval=1024)
        seed=SEEDS[args.run-1]
        rows=collect(d,seed,replay)
        summary=analyze(rows,seed,trace,replay)
        if not replay:
            print(json.dumps(dict(config=config,host=site,seed=seed,raw=rows,summary=summary),
                             sort_keys=True,separators=(",",":"),allow_nan=False))
            return
        if args.pilot:
            print(json.dumps(summary))
            return
        totals=Counter()
        for i,seed in enumerate(SEEDS,1):
            saved=json.loads((HERE/f"run{i}.json").read_bytes())
            require(saved["config"]==config and saved["seed"]==seed,"archive build or trace drift")
            require(analyze(saved["raw"],seed,trace,False)==saved["summary"],"archive summary drift")
            totals.update(saved["summary"]["totals"])
        print(json.dumps(dict(status="pass",replayed=True,smoke_trials=len(rows),archives=2,
                              epoch_sha256=meta["files"]["epoch_map.o"],atomic_sha256=meta["files"]["atomic_map.o"],
                              **totals),sort_keys=True))

if __name__=="__main__":
    main()
