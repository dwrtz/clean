"""Compare the pinned M13 scalar map with M14 and its locked-read control."""
import argparse
from array import array
import base64
from collections import Counter,defaultdict
from contextlib import ExitStack
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import platform
import random
import select
from statistics import median, quantiles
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

WORKERS=[1,2,4,8]
TRAFFIC=["uniform","hot"]
READS=[100,99,80,0]
IMPL=["m13","m14","locked"]
KEYS,CALLS,SEED=49152,160000,124281
WARMUPS=1
ROUNDS={"throughput":12,"latency":6}
FIELDS=("pass round traffic workers read_pct impl elapsed_ns skew_ns first_finish_ns target_lateness_ns "
        "puts misses first_key updated_reads checksum read_hist put_hist").split()
LINK=["gcc","-pthread","-fno-lto","timing.o","m13.o","atomic_map.o","locked.o","unit.o","allocator.o","-o","runner"]
PACKER=struct.Struct("<QI")

def require(ok,message):
    if not ok:
        raise ValueError(message)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def build(tmp):
    env={k:v for k,v in os.environ.items() if k not in {
        "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX","COMPILER_PATH","LIBRARY_PATH"}}
    def run(args):
        return sp.check_output(args,cwd=tmp,env=env,timeout=30)
    (tmp/"runtime").mkdir()
    for name in ["batch.h","cmap.h","atomic_map.h","runtime/atomic_map.c"]:
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    (tmp/"timing.c").write_bytes((HERE/"timing.c").read_bytes())
    for name,source,extra in (("timing","timing.c",[]),("atomic_map","runtime/atomic_map.c",[]),
                              ("control","runtime/atomic_map.c",["-DCM_LOCKED_READ"])):
        run([frontend.CLANG,*mutex.CC,*extra,"-c",source,"-o",name+".o"])
    for name in ("batch.o","unit.o","allocator.o"):
        a=ROOT/"evidence/batch"
        b=ROOT/"evidence/dispatch"
        require(digest(a/name)==digest(b/name)==json.loads((b/"receipt.json").read_bytes())["artifacts"][name],
                "changed M13 object "+name)
        (tmp/name).write_bytes((a/name).read_bytes())
    rename=[]
    for source,dest in (("batch","m13"),("control","locked")):
        syms=run(["nm","--defined-only","-g",source+".o"]).decode().splitlines()
        names=[s.split()[-1] for s in syms]
        require({"cm_create","cm_put","cm_get","cm_destroy","cm_batch"}<=set(names) and
                all(n.startswith("cm_") for n in names),"unexpected symbol")
        cmd=["objcopy"]+[f"--redefine-sym={s}={dest}_{s[3:]}" for s in names]+[source+".o",dest+".o"]
        run(cmd)
        rename.append(cmd)
        for n in (source,dest):
            run(["objcopy","-O","binary","--only-section=.text",n+".o",n+".text"])
        require((tmp/(dest+".text")).stat().st_size>0 and
                digest(tmp/(dest+".text"))==digest(tmp/(source+".text")),"renaming changed code")
    run(LINK)
    return dict(flags=mutex.CC,rename=rename,link=LINK,script=digest(Path(__file__)),
                files={str(p.relative_to(tmp)):digest(p) for p in sorted(tmp.rglob("*")) if p.is_file()})

def host():
    cpus=sorted(os.sched_getaffinity(0))
    require(len(cpus)>=2 and sys.byteorder=="little","need two CPUs and x86-64 Linux")
    model=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    return dict(allowed=cpus,coordinator=cpus[-1],exclusive=False,model=model,
                system=platform.platform(),libc=platform.libc_ver(),python=platform.python_version(),
                clang=sp.check_output([frontend.CLANG,"--version"],text=True).splitlines()[0],
                gcc=sp.check_output(["gcc","--version"],text=True).splitlines()[0])

def oracle():
    """Independently reconstruct method-neutral traces and final states."""
    mask=(1<<64)-1
    def mix(x):
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&mask
        x=((x^(x>>27))*0x94d049bb133111eb)&mask
        return x^(x>>31)
    keys=[mix(i+1) for i in range(KEYS)]
    initial=[mix(KEYS+i+1) for i in range(KEYS)]
    require(len(set(keys))==KEYS and 0 not in keys,"keys invalid")
    missed={mix(i+1+2*KEYS+3*CALLS) for i in range(CALLS)}
    require(not missed.intersection(keys) and 0 not in missed,"miss generator overlaps")
    base=[mix(i+1+2*KEYS)%KEYS for i in range(CALLS)]
    hot=[mix(i+1+2*KEYS+CALLS)%10!=0 for i in range(CALLS)]
    miss=[mix(i+1+2*KEYS+2*CALLS)%20==0 for i in range(CALLS)]
    traces={}
    for traffic in TRAFFIC:
        for reads in READS:
            changed=set()
            puts=first=misses=seen=0
            for i,k in enumerate(base):
                if traffic=="hot" and hot[i]:
                    k=0
                if i*37%100>=reads:
                    changed.add(k)
                    puts+=1
                elif miss[i]:
                    misses+=1
                    continue
                elif k in changed:
                    seen+=1
                first+=k==0
            check=0
            for i,k in enumerate(keys):
                check=mix(check^k^initial[i]^(mask if i in changed else 0))
            traces[f"{traffic}/{reads}"]=dict(puts=puts,first_key=first,misses=misses,
                                              changed=len(changed),sequential_updates=seen,checksum=check)
    return traces

def schedule(widths,smoke):
    rng=random.Random(SEED)
    cases=list(itertools.product(TRAFFIC,widths,READS))
    for mode,rounds in ROUNDS.items():
        orders={}
        for c in cases:
            rows=[rng.sample(IMPL,len(IMPL)) for _ in range(WARMUPS)]
            for _ in range(rounds//6):
                cycle=list(itertools.permutations(IMPL))
                rng.shuffle(cycle)
                rows.extend(cycle)
            orders[c]=rows
        for trial in ([-1] if smoke else range(-WARMUPS,rounds)):
            for c in rng.sample(cases,len(cases)):
                for name in orders[c][trial+WARMUPS]:
                    yield [mode,trial,*c,name]

def encode(samples):
    if not samples:
        return ""
    packed=b"".join(PACKER.pack(n,k) for n,k in sorted(Counter(samples).items()))
    return base64.b64encode(zlib.compress(packed,1)).decode("ascii")

def decode(raw):
    if not raw:
        return {}
    pairs=list(PACKER.iter_unpack(zlib.decompress(base64.b64decode(raw,validate=True))))
    require(all(n and k for n,k in pairs) and all(x[0]<y[0] for x,y in zip(pairs,pairs[1:])),"bad histogram")
    return dict(pairs)

def collect(tmp,widths,smoke):
    rows=[]
    with ExitStack() as stack:
        children={}
        try:
            for w in widths:
                children[w]=stack.enter_context(sp.Popen(["./runner",str(w)],cwd=tmp,
                                                         stdin=sp.PIPE,stdout=sp.PIPE))
            for row in schedule(widths,smoke):
                mode,trial,traffic,w,reads,impl=row
                p=children[w]
                line=f"{TRAFFIC.index(traffic)} {reads} {IMPL.index(impl)} {int(mode=='latency')}\n"
                p.stdin.write(line.encode())
                p.stdin.flush()
                require(select.select([p.stdout],[],[],30)[0],"runner timeout")
                fields=list(map(int,p.stdout.readline(300).split()))
                require(len(fields)==9,"missing measurement")
                r=p_hist=""
                if mode=="latency":
                    ticks=array("Q")
                    ticks.frombytes(p.stdout.read(CALLS*8))
                    require(len(ticks)==CALLS,"missing latency samples")
                    cut=CALLS*reads//100
                    r,p_hist=encode(ticks[:cut]),encode(ticks[cut:])
                rows.append(row+fields+[r,p_hist])
            for p in children.values():
                p.stdin.close()
                require(p.wait(timeout=5)==0 and not p.stdout.read(),"runner failed")
        finally:
            for p in children.values():
                if p.poll() is None:
                    p.kill()
    return rows

def quantile(hist,p):
    total=sum(hist.values())
    if not total:
        return None
    rank=0
    for ns in sorted(hist):
        rank+=hist[ns]
        if rank*100>=p*total:
            return ns

def analyze(raw,widths,traces,smoke):
    dt=defaultdict(list)
    overlap=Counter()
    hist=defaultdict(Counter)
    for row,expected in zip(raw,schedule(widths,smoke),strict=True):
        require(len(row)==len(FIELDS) and row[:6]==expected and
                all(type(x) is int and x>=0 for x in row[6:-2]),"malformed measurement")
        mode,trial,traffic,w,reads,impl=expected
        duration,skew,early,target,puts,misses,first,changed,digest_out,rd,wr=row[6:]
        require(skew<duration and 0<early<=duration and
                (w!=1 or (skew==0 and early==duration)),"inconsistent clocks")
        ref=traces[f"{traffic}/{reads}"]
        require([puts,misses,first,digest_out]==[ref[k] for k in ("puts","misses","first_key","checksum")]
                and changed<=CALLS-puts-misses and (w!=1 or changed==ref["sequential_updates"]),
                "invalid outputs")
        key=(traffic,w,reads,impl)
        if mode=="latency":
            cost=0
            for kind,n,encoded in (("read",CALLS-puts,rd),("put",puts,wr)):
                ns=decode(encoded)
                require(sum(ns.values())==n and all(x<=duration for x in ns),"invalid latency samples")
                cost+=sum(x*k for x,k in ns.items())
                if trial>=0:
                    hist[key,kind].update(ns)
            require(cost<=duration*w,"excess latency")
        else:
            require(rd==wr=="","unexpected sample")
            if trial>=0:
                dt[key].append(duration)
        if trial>=0:
            overlap[key,mode]+=skew>=early
    if smoke:
        return
    results=[]
    for traffic,w,reads in itertools.product(TRAFFIC,widths,READS):
        case=traffic,w,reads
        out=dict(traffic=traffic,workers=w,read_pct=reads,rounds=ROUNDS["throughput"])
        for name in IMPL:
            key=(*case,name)
            require(len(dt[key])==ROUNDS["throughput"],"incorrect round count")
            out[name+"_mops"]=median(CALLS*1000/ns for ns in dt[key])
            for kind in ("read","put"):
                for p in (50,95,99):
                    out[f"{name}_{kind}_p{p}_ns"]=quantile(hist[key,kind],p)
            for mode in ROUNDS:
                out[f"{name}_{mode}_partial_overlap"]=overlap[key,mode]
        def ratio(comp,workers=w):
            return [a/b for a,b in zip(dt[traffic,workers,reads,comp],dt[*case,"m14"],strict=True)]
        gain=ratio("m13")
        control=ratio("locked")
        q=quantiles(gain,n=10,method="inclusive")
        out.update(speedup=median(gain),p10_speedup=q[0],p90_speedup=q[-1],
                   wins=sum(x>1 for x in gain),vs_locked=median(control),wins_locked=sum(x>1 for x in control),
                   m14_vs_one=median(ratio("m14",1)),m14_vs_single_m13=median(ratio("m13",1)))
        results.append(out)
    return results

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    cli.add_argument("--pilot",action="store_true")
    a=cli.parse_args()
    info=host()
    widths=[w for w in WORKERS if w<len(info["allowed"])]
    traces=oracle()
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        meta=build(tmp)
        config=dict(build=meta,trace=traces,seed=SEED,rounds=ROUNDS,keys=KEYS,calls=CALLS,
                    warmups=WARMUPS,fields=FIELDS,impl=IMPL,shards=16)
        raw=collect(tmp,widths,a.check or a.pilot)
        results=analyze(raw,widths,traces,a.check or a.pilot)
        if a.pilot:
            print(json.dumps(dict(status="pass",runs=len(raw),methods=IMPL)))
            return
        if not a.check:
            print(json.dumps(dict(config=config,host=info,widths=widths,raw=raw,results=results),
                             sort_keys=True,separators=(",",":"),allow_nan=False))
            return
        saved=[json.loads((HERE/file).read_bytes()) for file in ("results.json","replication.json")]
        for d in saved:
            require(d["config"]==config and d["widths"]==WORKERS,"binary or schedule changed")
            require(analyze(d["raw"],WORKERS,traces,False)==d["results"],"summary changed")
        require(saved[0]["host"]==saved[1]["host"] and saved[0]["raw"]!=saved[1]["raw"],"bad replication")
        cases=len(saved[0]["results"])*len(IMPL)
        print(json.dumps(dict(status="pass",runs=len(raw)//2,latency_runs=len(raw)//2,
                         replayed=True,identical_runner=True,recorded_cases=cases,archives=len(saved),
                         throughput_requests=2*cases*ROUNDS["throughput"]*CALLS,
                         latency_requests=2*cases*ROUNDS["latency"]*CALLS,
                         atomic_sha256=meta["files"]["atomic_map.o"]),sort_keys=True))

if __name__=="__main__":
    main()
