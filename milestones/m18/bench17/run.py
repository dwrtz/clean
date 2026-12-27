"""Paired M15, M16, segmented control and M17 with continuous readers, concurrent growth and live collection."""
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

READERS=[0,7]
WIDTHS=[1,16]
MODES=["throughput","latency"]
BUILDS=["m15","m16","early","m17"]
PHASES=["ordinary","reserve","init","copy","publish","segment"]
PRE,END,PERIOD=8192,196608,65536
FULL=262144
TRACES=[(1,END),(16,END),(1,FULL)]
ROUNDS=8
SEEDS=[175121,756211]
FIELDS=("writer_start writer_end base_bytes pre_bytes peak_bytes mid_bytes final_bytes "
        "pre_releases live_releases post_releases allocations checksum sequence scans markers").split()
LINK=["gcc","-pthread","-fno-lto","race.o","segmented_map.o","old.o","inc.o","early.o",
      *("-Wl,--wrap="+f for f in ["malloc","calloc","aligned_alloc","free"]),"-o","runner"]
PACK=struct.Struct("<QQ")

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
    modules=["epoch_map","incremental_map","segmented_map"]
    for f in ["cmap.h","batch.h",*(n+".h" for n in modules),*("runtime/"+n+".c" for n in modules)]:
        (d/f).write_bytes((ROOT/f).read_bytes())
    (d/"race.c").write_bytes((HERE/"race.c").read_bytes())
    for f in ["race.c",*("runtime/"+n+".c" for n in modules)]:
        run([frontend.CLANG,*mutex.CC,"-c",f,"-o",Path(f).stem+".o"])
    control=[*mutex.CC,"-DCM_EARLY","-c","runtime/segmented_map.c","-o","control.o"]
    run([frontend.CLANG,*control])
    for n in modules[:2]:
        require(digest(d/(n+".o"))==digest(ROOT/"evidence"/n.split("_")[0]/(n+".o")),n+" object mismatch")
    require(digest(d/"segmented_map.o")=="24235340a8e7fec6d4050488cfe99751787da0f2cd04568a84bd11778f149a93",
            "M17 object mismatch")
    require(digest(d/"control.o")=="196abf939956bfb3a44dd2356795f3fb4c5907d884642ff35619c3a1273a0158",
            "control object mismatch")
    rename=[]
    for obj,label in [("epoch_map","old"),("incremental_map","inc"),("control","early")]:
        names=[s.split()[-1] for s in run(["nm","--defined-only","-g",obj+".o"]).decode().splitlines()]
        require(set(names)=={"cm_create","cm_put","cm_get","cm_collect","cm_destroy","cm_batch",
                    "cm_pin","cm_unpin","cm_lookup"},obj+" symbols changed")
        rename.append(["objcopy"]+[f"--redefine-sym={s}={label}_{s[3:]}" for s in names]+[obj+".o",label+".o"])
        run(rename[-1])
        for name in (obj,label):
            run(["objcopy","-O","binary","--only-section=.text",name+".o",name+".text"])
        require((d/(obj+".text")).stat().st_size>0 and digest(d/(obj+".text"))==digest(d/(label+".text")),
                "symbol renaming changed "+obj+" instructions")
    run(LINK)
    return dict(flags=mutex.CC,control=control,rename=rename,link=LINK,script=digest(Path(__file__)),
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
    keys=set()
    results={}
    pairs=[]
    h=0
    for i in range(1,FULL+1):
        k,v=mix(i),mix(i+END)
        require(k and v and k not in keys,"colliding key")
        keys.add(k)
        pairs.append((k,v))
        h=mix(h^k^v)
        if i in (END,FULL): results["checksum"+str(i)]=h
    def trace(reader):
        h=miss=0
        for j in range(PERIOD):
            x=reader*PERIOD+j
            if mix(x+2*END)%20:
                k,v=pairs[mix(x+5*END)%PRE]
                h=mix(h^k^v)
            else:
                k=mix(x+8*END)
                require(k not in keys and k,"miss generator collision")
                h=mix(h^k)
                miss+=1
        return [h,miss]
    results["streams"]=[trace(j) for j in range(max(READERS))]
    for (width,limit),impl in itertools.product(TRACES,BUILDS):
        segmented=impl in ("m17","early")
        base=16512+128*width
        used=[0]*width
        caps=[0]*width
        private=[0]*width
        attached=[0]*width
        alloc=1
        signature=paid=retired_bytes=0
        marks=[]
        freq=[0]*len(PHASES)
        sizes={}
        def header(c): return 32+8*((c+1023)//1024) if segmented else 24
        def table(c): return header(c)+16*c
        def request(size):
            nonlocal alloc,signature
            alloc+=1
            signature=mix(signature^(step<<32)^size)
        for step,(k,_) in enumerate(pairs[:limit],1):
            shard=k%width
            used[shard]+=1
            n=used[shard]
            c=caps[shard]
            nxt=2*c+1 if c else 15
            publish=n>c//2
            span=(c+32)//32 if impl=="m17" else (c+1)//8
            remaining=(c+1)//2-n
            reserve=c>0 and remaining==2*span-1 and impl!="m15"
            segment=False
            if reserve:
                require(not private[shard],"second shadow")
                private[shard]=nxt
                request(header(nxt) if segmented else table(nxt))
                if not segmented: attached[shard]=nxt
            if segmented and private[shard] and remaining>=span:
                initialized=min(nxt,(2*span-remaining)*(64 if impl=="m17" else 16))
                if initialized>attached[shard]:
                    segment=not reserve
                    slots=min(1024,nxt-attached[shard])
                    request(16*slots)
                    attached[shard]+=slots
                require(attached[shard]>=initialized,"missing segment")
            if publish:
                if impl=="m15" or c==0:
                    if segmented:
                        request(header(nxt))
                        request(16*nxt)
                    else: request(table(nxt))
                else:
                    require(private[shard]==nxt and attached[shard]==nxt,"incomplete successor")
                attached[shard]=private[shard]=0
                caps[shard]=nxt
                if c:
                    paid+=1
                    if step>PRE: retired_bytes+=table(c)
            if step>PRE:
                phase=4 if publish else 1 if reserve else 5 if segment else 0 if not private[shard] else (
                      2 if remaining>=span else 3)
                freq[phase]+=1
                if publish or reserve or segment: marks.append([step,phase,c])
            if step in (PRE,limit):
                active=sum(map(table,caps))+base
                shadow=sum(header(c)+16*t for c,t in zip(private,attached) if c)
                sizes[str(step)]=dict(capacity=caps[:],population=used[:],private=private[:],attached=attached[:],
                    active=active,shadow=shadow,bytes=active+shadow,allocs=alloc,retired=paid,sequence=signature)
        results[f"{width}/{limit}/{impl}"]=dict(marks=marks,phase_counts=freq,pre=sizes[str(PRE)],
            end=sizes[str(limit)],base=base,retired_bytes=retired_bytes)
    return results

def memory(d):
    commands="".join(f"0 0 0 {i} 0\n" for i in range(len(BUILDS)))
    records=sp.check_output(["./runner"],input=commands.encode(),cwd=d,timeout=60).splitlines()
    keys=sorted(set(range(131072,262145,4096))|{131073,131136,131137,229377,229392,229393,245761,262143,262145})
    result={name:[] for name in BUILDS}
    for line,(name,n) in zip(records,itertools.product(BUILDS,keys),strict=True):
        segmented=name in ("early","m17")
        current=524287 if n<262144 else 1048575
        start=(current+1)*(7 if name=="m17" else 4)//16
        def storage(cap,initialized):
            if not initialized: return 0,0
            if not segmented: return 24+16*cap,1
            parts=(min(cap,initialized)+1023)//1024
            return 32+8*((cap+1023)//1024)+16*min(cap,parts*1024),1+parts
        active,na=storage(current,current)
        shadow,ns=storage(2*current+1,0 if name=="m15" else max(n-start,0)*(64 if name=="m17" else 16))
        observed=list(map(int,line.split()))
        require(observed==[n,16640+active+shadow,1+na+ns],"memory checkpoint mismatch")
        result[name].append([*observed,shadow])
    return result

def schedule(seed,replay):
    rng=random.Random(seed)
    for mode in MODES:
        cases=list(itertools.product(TRACES,READERS))
        orders={}
        for case in cases:
            orders[case]=[rng.sample(BUILDS,4)]
            # Balanced Latin squares. In each four trials, each provider
            # occupies each position and follows every other provider once.
            for _ in range(ROUNDS//4):
                chosen=rng.sample(BUILDS,4)
                for shift in rng.sample(range(4),4):
                    orders[case].append([chosen[(j+shift)%4] for j in (0,1,3,2)])
        for trial in range(-1,0 if replay else ROUNDS):
            for (width,limit),n in rng.sample(cases,len(cases)):
                for name in orders[(width,limit),n][trial+1]:
                    yield [mode,trial,width,n,name,limit]

def pack(fields):
    peak,*pairs=fields
    data=b"".join(PACK.pack(*p) for p in zip(pairs[::2],pairs[1::2],strict=True))
    return [peak,base64.b64encode(zlib.compress(data,1)).decode()]

def unpack(h,n,is_read=False):
    peak,b64=h
    raw=zlib.decompress(base64.b64decode(b64,validate=True))
    pairs=list(PACK.iter_unpack(raw))
    limit=peak if (not is_read or peak<4096) else 4096+peak.bit_length()-1
    require(sum(k for x,k in pairs)==n and all(0<x<=limit and k and (not is_read or x<4096 or x>=4108) for x,k in pairs)
            and all(a[0]<b[0] for a,b in zip(pairs,pairs[1:])) and
            ((n==0 and peak==0) or (n and pairs[-1][0]==limit)),"histogram mismatch")
    return dict(pairs)

def collect(d,seed,replay):
    measurements=[]
    with sp.Popen(["./runner"],cwd=d,stdin=sp.PIPE,stdout=sp.PIPE) as p:
        try:
            def fields():
                line=p.stdout.readline(1024*1024)
                require(line.endswith(b"\n"),"runner failed")
                return list(map(int,line.split()))
            for case in schedule(seed,replay):
                mode,_,width,n,name,limit=case
                p.stdin.write(f"{width} {MODES.index(mode)} {n} {BUILDS.index(name)} {limit}\n".encode())
                p.stdin.flush()
                vals=fields()
                streams=[fields() for _ in range(n)]
                scans=[fields() for _ in range(vals[-2])]
                read=pack(fields())
                writes=[pack(fields()) for _ in PHASES]
                marks=[fields() for _ in range(vals[-1])]
                measurements.append([case,vals,streams,scans,read,writes,marks])
            p.stdin.close()
            require(p.wait(timeout=30)==0 and not p.stdout.read(),"runner failed")
        finally:
            if p.poll() is None:
                p.kill()
    return measurements

def quantile(h,p,is_read=False):
    total=sum(h.values())
    cum=0
    for x in sorted(h):
        cum+=h[x]
        if cum*10000>=p*total:
            return x if not is_read or x<4096 else (1<<(x-4096+1))-1

def audit(row,expected,oracle):
    case,raw,streams,scans,hr,hw,marks=row
    require(case==expected and len(raw)==len(FIELDS) and all(type(x) is int and x>=0 for x in raw),
            "measurement fields")
    mode,_,width,n,name,limit=case
    timed=mode=="latency"
    ref=oracle[f"{width}/{limit}/{name}"]
    before=ref["pre"]
    end=ref["end"]
    a,b,base,pre,peak,mid,final,first,online,after,total,checksum,sequence,calls,mcount=raw
    uncollected=final+ref["retired_bytes"]
    require(base==ref["base"] and pre==before["bytes"] and final==end["bytes"] and
            total==end["allocs"] and sequence==end["sequence"] and first==before["retired"] and
            online+after==end["retired"]-first and checksum==oracle["checksum"+str(limit)],"allocation or key oracle")
    require(pre<=peak<=uncollected and final<=mid<=peak and
            (not online)==(mid==uncollected) and (not after)==(mid==final),"memory accounting")
    require(len(streams)==n and all(0<=s<e and count>0 and count%64==0 for s,e,count,h,m in streams)
            and [r[3:] for r in streams]==oracle['streams'][:n],"reader data")
    lo=min([a]+[x[0] for x in streams])
    hi=max([b]+[x[1] for x in streams])
    start=max([a]+[x[0] for x in streams])
    require(a<b and all(b<=x[1] for x in streams),"invalid stop")
    put_count=limit-PRE
    read_count=sum(x[2] for x in streams)
    require(len(scans)==calls and (not calls or n) and sum(x[3] for x in scans)==online,"scan count")
    observed=mark=before_stop=0
    for ticket,s,e,amount in scans:
        require(mark<ticket<put_count and ticket%1024==0 and a<=s<e and observed<=s and
                amount>=0,"scan order")
        if e<=b:
            before_stop+=amount
        mark,observed=ticket,e
    rh=unpack(hr,read_count if timed else 0,True)
    wh={phase:unpack(h,num if timed else 0)
        for phase,h,num in zip(PHASES,hw,ref["phase_counts"],strict=True)}
    require(len(marks)==mcount and [mark[:3] for mark in marks]==(ref["marks"] if timed else []),
            "unexpected publication index")
    for phase in (1,4,5):
        require(dict(Counter(m[3] for m in marks if m[1]==phase))==wh[PHASES[phase]],"event histogram")
    all_h=Counter()
    for h in wh.values():
        all_h.update(h)
    require(hr[0]<=hi-lo and sum(x*y for x,y in all_h.items())<=b-a,"bad durations")
    wh.update(put=all_h,read=rh)
    return dict(reads=read_count,puts=put_count,span_ns=hi-lo,reader_max=hr[0],
                read_mps=read_count*1000/(hi-lo),write_mps=put_count*1000/(b-a),
                no_overlap=start>=b,peak=peak,mid=mid,pre=pre,final=final,private=end["shadow"],
                released=online,before_stop=before_stop,post=after,calls=calls,
                scan_ns=sum(x[2]-x[1] for x in scans),hist=wh)

def analyze(rows,seed,oracle,replay):
    grouped=defaultdict(list)
    totals=Counter()
    for row,case in zip(rows,schedule(seed,replay),strict=True):
        result=audit(row,case,oracle)
        mode,trial,width,n,name,limit=case
        if trial<0 and not replay: continue
        grouped[mode,width,n,name,limit].append(result)
        totals[mode+"_reads"]+=result["reads"]
        totals[mode+"_writes"]+=result["puts"]
        totals["trials"]+=1
        totals["cutovers_timed"]+=sum(result["hist"]["publish"].values())
        totals["segment_steps_timed"]+=sum(result["hist"]["segment"].values())
        if n:
            totals["online_trials"]+=1
            totals["released_before_stop"]+=result["before_stop"]
            totals["released_during_pass"]+=result["released"]
            totals["released_after_join"]+=result["post"]
    summary=[]
    for (width,limit),n,name in itertools.product(TRACES,READERS,BUILDS):
        d=grouped["throughput",width,n,name,limit]
        lat=grouped["latency",width,n,name,limit]
        line=dict(limit=limit,width=width,readers=n,provider=name,rounds=len(d))
        for k in ["read_mps","write_mps","peak","mid","pre","final","private","released","before_stop",
                  "post","calls","scan_ns","span_ns"]:
            line[k]=median(r[k] for r in d)
        for mode,rr in (("throughput",d),("latency",lat)):
            line[mode+"_partial"]=sum(x["no_overlap"] for x in rr)
        for k in PHASES+["read","put"]:
            h=Counter()
            for row in lat: h.update(row["hist"][k])
            if not h: continue
            line[k+"_count"]=sum(h.values())
            line[k+"_max_ns"]=max(h) if k!="read" else max(row["reader_max"] for row in lat)
            line[k+"_max_median_ns"]=median(max(row["hist"][k]) if k!="read"
                                       else row["reader_max"] for row in lat)
            for q in [5000,9900,9990,9999]:
                line[f"{k}_q{q}_ns"]=quantile(h,q,k=="read")
            if k!="read":
                line[k+"_total_ns"]=sum(x*y for x,y in h.items())
                for threshold in [10,50,100,1000]:
                    line[f"{k}_ge{threshold}us"]=sum(y for x,y in h.items() if x>=threshold*1000)
        for q in (9900,9990,9999):
            line[f"put_q{q}_median_ns"]=median(quantile(row["hist"]["put"],q) for row in lat)
        for provider in ["m15","m16","early"]:
            for k in (["read","write"] if n else ["write"]):
                base=grouped["throughput",width,n,provider,limit]
                ratios=[a[k+"_mps"]/b[k+"_mps"] for a,b in zip(d,base,strict=True)]
                line[k+"_vs_"+provider]=median(ratios)
                line[k+"_wins_vs_"+provider]=sum(x>1 for x in ratios)
            base=grouped["latency",width,n,provider,limit]
            for q in (9900,9990,9999):
                line[f"put_q{q}_wins_vs_"+provider]=sum(
                    quantile(a["hist"]["put"],q)<quantile(b["hist"]["put"],q)
                    for a,b in zip(lat,base,strict=True))
            for k in ["put","publish"]:
                ratios=[max(b["hist"][k])/max(a["hist"][k]) for a,b in zip(lat,base,strict=True)]
                line[k+"_max_ratio_vs_"+provider]=median(ratios)
                line[k+"_max_wins_vs_"+provider]=sum(x>1 for x in ratios)
        summary.append(line)
    return {"totals":dict(totals),"rows":summary}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument("--check",action="store_true")
    mode.add_argument("--pilot",action="store_true")
    cli.add_argument("--run",type=int,choices=(1,2),default=1)
    args=cli.parse_args()
    site=host()
    replay=args.pilot or args.check
    require(replay or len(site["allowed"])>=9,"full experiment requires 9 CPUs")
    trace=oracle()
    with TemporaryDirectory() as path:
        d=Path(path)
        meta=build(d)
        config=dict(memory=memory(d),providers=BUILDS,build=meta,oracle=trace,readers=READERS,seeds=SEEDS,rounds=ROUNDS,
                    fields=FIELDS,base=PRE,traces=list(map(list,TRACES)),phases=PHASES,
                    period=PERIOD,widths=WIDTHS,group=64,interval=1024)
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
        require(digest(ROOT/"evidence/segmented/segmented_map.o")==meta["files"]["segmented_map.o"],
                "M17 evidence mismatch")
        totals=Counter()
        for i,seed in enumerate(SEEDS,1):
            saved=json.loads((HERE/f"run{i}.json").read_bytes())
            require(saved["config"]==config and saved["seed"]==seed,"archive build or trace drift")
            require(analyze(saved["raw"],seed,trace,False)==saved["summary"],"archive summary drift")
            totals.update(saved["summary"]["totals"])
        print(json.dumps(dict(status="pass",replayed=True,smoke_trials=len(rows),archives=2,
                              epoch_sha256=meta["files"]["epoch_map.o"],incremental_sha256=meta["files"]["incremental_map.o"],
                              segmented_sha256=meta["files"]["segmented_map.o"],control_sha256=meta["files"]["control.o"],
                              checkpoints=sum(map(len,config["memory"].values())),**totals),sort_keys=True))

if __name__=="__main__":
    main()
